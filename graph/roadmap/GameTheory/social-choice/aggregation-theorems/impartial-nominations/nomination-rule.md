# Nomination rules

Let $N$ be a set of agents. A *nomination rule* is a function $\phi : N^N_- \to N$ that selects a single winner $\phi(x)$ for each [nomination profile](nomination-profile.md) $x$, in which every agent nominates one other agent. The model uses a finite set of $n = |N| \ge 2$ agents, but the function type makes sense for any $N$. For $N$ empty there is no rule, and for $N$ a singleton the domain of the rule is empty.

The six axioms considered here are [impartiality](impartiality.md), [positive unanimity](positive-unanimity.md), [negative unanimity](negative-unanimity.md), [no exclusion](no-exclusion.md), [monotonicity](monotonicity.md) and [anonymous ballots](anonymous-ballots.md). None is required in the definition of a rule.

## Sources

- R. Holzman and H. Moulin, [*Impartial Nominations for a Prize*](https://doi.org/10.3982/ECTA10523), *Econometrica* 81(1) (2013), Definition 1, p. 174 (finite model) (not read; unverified).
