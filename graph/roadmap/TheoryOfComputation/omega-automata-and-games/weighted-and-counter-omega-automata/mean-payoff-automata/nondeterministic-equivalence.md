# Equivalence is undecidable for nondeterministic mean-payoff automata

For two finite nondeterministic mean-payoff automata $A$ and $B$ over the same finite alphabet $\Sigma$, it is undecidable whether

$$
\forall w\in\Sigma^\omega,\quad L_A(w)=L_B(w).
$$

Both automata have total transitions and rational weights. Each word value is the supremum over runs on the word of their lower mean payoffs (the limit inferior of prefix averages). The problem is also undecidable when both automata use upper mean payoffs instead.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion is undecidable for nondeterministic mean-payoff automata](nondeterministic-inclusion.md)
- [Nondeterministic mean-payoff automata are closed under maximum](nondeterministic-maximum.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §2 (pointwise order and maximum), §5, Theorem 5 (language equivalence); [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5.
