# Inclusion is undecidable for nondeterministic mean-payoff automata

Fix either the limit inferior or the limit superior of prefix-average weights as the run payoff. Given two finite nondeterministic mean-payoff automata $A$ and $B$ over the same finite alphabet $\Sigma$, with total transitions and rational weights, no algorithm decides whether

$$
\forall w\in\Sigma^\omega,\quad L_A(w)\leq L_B(w).
$$

Each word value is the supremum of the payoffs of the automaton's runs on that word. Quantitative universality at a rational threshold $\nu$ is the special case in which the left language is constant with value $\nu$.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality is undecidable for nondeterministic mean-payoff automata](nondeterministic-universality.md)
- [Universality is pointwise inclusion of the constant threshold language](../universal-at-iff-const-le.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §2 (inclusion and the constant left language) and §5, Theorem 5.
