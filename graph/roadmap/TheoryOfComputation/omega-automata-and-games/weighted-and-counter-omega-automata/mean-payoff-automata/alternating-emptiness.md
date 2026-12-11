# Emptiness is undecidable for alternating mean-payoff automata

Given a finite alternating mean-payoff automaton $A$ with rational weights on a finite alphabet $\Sigma$ and a rational threshold $\nu$, no algorithm decides whether

$$
\exists w\in\Sigma^\omega,\quad L_A(w)\geq\nu.
$$

This existential test is called quantitative emptiness. The word value is the supremum over run trees of the infimum of the branch payoffs, using the automaton's lower or upper mean-payoff convention on the prefix-average weights. Equality with the threshold counts.

## Depends on

- [Word values of alternating mean-payoff automata](alternating-word-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality is undecidable for nondeterministic mean-payoff automata](nondeterministic-universality.md)
- [The threshold transfer to alternating emptiness](alternating-emptiness-transfer.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§2 and 5, Theorem 5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5 (reduction from nondeterministic universality).
