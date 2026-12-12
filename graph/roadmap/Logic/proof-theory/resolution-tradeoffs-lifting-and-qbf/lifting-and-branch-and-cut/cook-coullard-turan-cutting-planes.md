# Cook–Coullard–Turán: cutting planes simulate resolution and prove pigeonhole

Cutting planes polynomially simulates resolution, and it has polynomial-size refutations of the pigeonhole principle, which needs exponential-size resolution refutations; so cutting planes is strictly stronger than resolution.

**Theorem (Cook–Coullard–Turán, 1987).** Encode a clause $\ell_1 \vee \cdots \vee \ell_k$ over variables $x_1, \ldots, x_n$ as the integer inequality $\sum_{i=1}^{k} \ell_i \ge 1$, where the literal $\neg x$ is read as $1 - x$, and add the bounds $0 \le x_j \le 1$. Measure a cutting-planes refutation by its number of lines and its size by the total number of symbols, coefficients written in binary.

1. If a CNF formula $F$ on $n$ variables has a resolution refutation consisting of $L$ clauses, then the inequality encoding of $F$ has a cutting-planes refutation with at most $(n + 2)L$ lines, in which every coefficient has absolute value at most $2$.
2. For every $n \ge 1$, the inequality encoding of the pigeonhole principle $\mathrm{PHP}^{n+1}_n$ has cutting-planes refutations of size polynomial in $n$, whereas by Haken's theorem every resolution refutation of $\mathrm{PHP}^{n+1}_n$ has $2^{\Omega(n)}$ clauses.

## Expansion

Simulation: to resolve $C \vee x$ and $D \vee \neg x$, add their inequalities; the $x$ terms cancel against $1 - x$, leaving $\sum_{\ell \in C} \ell + \sum_{\ell \in D} \ell \ge 1$, in which literals of $C \cap D$ have coefficient $2$. Adding the bound $\ell \ge 0$ once for every literal occurring in only one of $C, D$ makes all coefficients equal to $2$, and dividing by $2$ with rounding up yields the inequality of $C \vee D$. Each step uses at most $n + 2$ lines. Pigeonhole: summing the pigeon inequalities gives $\sum_{i,j} x_{ij} \ge n + 1$; for each hole the inequality $\sum_i x_{ij} \le 1$ is derived from the pairwise clauses $x_{ij} + x_{i'j} \le 1$ by an inductive sequence of additions and roundings, and summing over holes gives $\sum_{i,j} x_{ij} \le n$, a contradiction.

Key unstated prerequisites needed before this node is ready for formalization:

- Cutting planes proof system: addition, multiplication by positive integers, and division with rounding.
- Translation of clauses into linear inequalities and the polynomial simulation step for one resolution inference.
- Derivation of hole inequalities $\sum_i x_{ij} \le 1$ from pairwise exclusion inequalities.

## Depends on

- [Cook–Reckhow propositional proof systems](../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Haken's lower bound for the pigeonhole principle](../../../propositional-logic/propositional-proof-complexity/haken-s-lower-bound-for-the-pigeonhole-principle.md)

## Proof depends on

- [Cook–Reckhow propositional proof systems](../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Haken's lower bound for the pigeonhole principle](../../../propositional-logic/propositional-proof-complexity/haken-s-lower-bound-for-the-pigeonhole-principle.md)

## Sources

- W. Cook, C. R. Coullard and Gy. Turán, "On the complexity of cutting-plane proofs", Discrete Applied Mathematics 18(1) (1987), 25–38, [doi:10.1016/0166-218X(87)90039-4](https://doi.org/10.1016/0166-218X%2887%2990039-4) (simulation of resolution and polynomial-size pigeonhole proofs).
