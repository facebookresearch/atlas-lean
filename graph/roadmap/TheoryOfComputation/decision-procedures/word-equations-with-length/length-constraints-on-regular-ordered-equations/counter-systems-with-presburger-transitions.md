# Counter systems with Presburger transitions

A counter system has finitely many control states and finitely many counters, whose values are natural numbers. Each transition relates the counter values before and after a step by a formula of Presburger arithmetic.

A **counter system** $\mathcal C = (X, Q, \Delta)$ consists of a finite set $X = \{x_1, \dots, x_m\}$ of *counters*, a finite set $Q$ of *control states*, and a finite set $\Delta$ of *transitions* $(q, \Phi, q')$. Here $q, q' \in Q$, and $\Phi(\bar x, \bar x')$ is a first-order formula over $(\mathbb N, 0, 1, +, \le)$ whose free variables are among the counters $x_1, \dots, x_m$ and their primed copies $x'_1, \dots, x'_m$.

- A *configuration* is a pair $(q, \mathbf v)$ of a control state $q$ and a vector $\mathbf v \in \mathbb N^X$ of counter values.
- There is a *step* $(q, \mathbf v) \to (q', \mathbf v')$ when some transition $(q, \Phi, q') \in \Delta$ has $\Phi(\mathbf v, \mathbf v')$ true. A *run* is a finite sequence of steps, and $\to^*$ is the reflexive and transitive closure of $\to$.
- For a set $S$ of configurations, $\mathrm{pre}^*(S)$ is the set of configurations $s$ with $s \to^* s'$ for some $s' \in S$.
- The *control structure* of $\mathcal C$ is the directed graph with vertex set $Q$ and one edge from $q$ to $q'$, labelled $\Phi$, for each transition $(q, \Phi, q') \in \Delta$.

Three transition formulas recur. For a counter $y$ and a counter $z \ne y$:

- $\mathrm{ID}$ is the conjunction of $x' = x$ over all counters $x$;
- $\mathrm{DEC}_y$ is $y > 0 \wedge y' = y - 1$ together with $x' = x$ for every counter $x \ne y$;
- $\mathrm{SUB}_{y,z}$ is $0 < z \le y \wedge y' = y - z$ together with $x' = x$ for every counter $x \ne y$.

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)

## Proof depends on

None.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 2 (counter systems with Presburger transition relations, their transition systems, $\mathrm{pre}^*$ and control structure) and Section 4 (the formulas $\mathrm{ID}$, $\mathrm{SUB}_{y,z}$ and $\mathrm{DEC}_y$).
