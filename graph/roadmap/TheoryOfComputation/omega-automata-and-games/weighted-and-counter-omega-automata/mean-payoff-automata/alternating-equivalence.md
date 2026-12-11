# Equivalence is undecidable for alternating mean-payoff automata

Given two finite alternating mean-payoff automata $A$ and $B$ with rational weights on the same finite alphabet $\Sigma$, no algorithm decides whether

$$
\forall w\in\Sigma^\omega,\quad L_A(w)=L_B(w).
$$

The value of a word is the supremum over its run trees of the infimum of the payoffs of their branches. The payoff of a branch uses the limit inferior or limit superior of the averages of its transition weights over nonempty prefixes.

## Depends on

- [Word values of alternating mean-payoff automata](alternating-word-value.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equivalence is undecidable for nondeterministic mean-payoff automata](nondeterministic-equivalence.md)

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§1–2 (branching modes and pointwise equivalence) and §5, Theorem 5.
