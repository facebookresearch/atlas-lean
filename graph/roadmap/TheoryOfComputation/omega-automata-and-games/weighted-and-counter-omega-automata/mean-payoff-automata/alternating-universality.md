# Universality is undecidable for alternating mean-payoff automata

Given a finite alternating mean-payoff automaton $A$ with rational weights over a finite alphabet $\Sigma$ and a rational threshold $\nu$, it is undecidable whether every $w\in\Sigma^\omega$ satisfies $L_A(w)\geq\nu$. For a fixed word, $L_A(w)$ is the supremum over its run trees of the infimum of the branch payoffs. A branch payoff is the lower or the upper limit of its prefix-average weights, according to the automaton's mean-payoff convention.

## Depends on

- [Word values of alternating mean-payoff automata](alternating-word-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality is undecidable for nondeterministic mean-payoff automata](nondeterministic-universality.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§2 and 5, Theorem 5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5 (reduction from nondeterministic universality).
