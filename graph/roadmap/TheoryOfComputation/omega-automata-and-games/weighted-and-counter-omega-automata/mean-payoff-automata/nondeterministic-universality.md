# Universality is undecidable for nondeterministic mean-payoff automata

Given a finite nondeterministic mean-payoff automaton $A$ over a finite alphabet $\Sigma$, with total transitions and rational weights, and a rational threshold $\nu$, no algorithm decides whether

$$
\forall w\in\Sigma^\omega,\quad L_A(w)\geq\nu.
$$

Here $L_A(w)$ is the supremum over runs of $A$ on $w$ of the limit inferior of the average transition weights of their nonempty prefixes. The result also holds with limit superior in place of limit inferior.

## Proof sketch

Chatterjee and coauthors view the transitions of a blind game as those of a nondeterministic automaton. The player who cannot see the state chooses the word. Once that word is fixed, resolving the transitions gives exactly the possible runs on it, with the same payoffs as the resulting plays. The supremum over the responding player's choices is therefore the word value. The blind-game threshold test quantifies over every such word.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The dual threshold problem for blind mean-payoff games](dual-blind-game-threshold.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§2 and 5, Theorem 5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5.
