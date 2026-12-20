# Inclusion is undecidable for alternating mean-payoff automata

Let $A$ and $B$ be finite alternating mean-payoff automata with rational weights on a common finite alphabet $\Sigma$. Each assigns a word the supremum over its run trees of the infimum of the mean payoffs along their branches, using the lower or upper limit of prefix averages. No algorithm decides for all such inputs whether

$$
\forall w\in\Sigma^\omega,\quad L_A(w)\leq L_B(w).
$$

## Depends on

- [Word values of alternating mean-payoff automata](alternating-word-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion is undecidable for nondeterministic mean-payoff automata](nondeterministic-inclusion.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§1–2 (branching modes and pointwise inclusion) and §5, Theorem 5.
