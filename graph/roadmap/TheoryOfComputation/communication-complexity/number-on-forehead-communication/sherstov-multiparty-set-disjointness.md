# Sherstov: multiparty number-on-forehead complexity of set disjointness

Sherstov proved a near-optimal number-on-forehead lower bound for set disjointness that is polynomial in n for any constant number of players.

**Theorem (Sherstov, 2016).** For $k \ge 2$ let $\mathrm{DISJ}_{k,n}(x_1, \dots, x_k) = 1$ if and only if there is no $j \in [n]$ with $x_{1,j} = \dots = x_{k,j} = 1$. In the $k$-party number-on-forehead model, the randomized communication complexity of $\mathrm{DISJ}_{k,n}$ with error $1/3$ is $\Omega(\sqrt{n}/(2^k k))$.

## Expansion

Sherstov develops a multiparty version of the pattern matrix method with a directional derivative technique: the AND–OR composition defining disjointness is shown to have large approximate degree together with a dual object whose correlations with cylinder intersections decay geometrically in the number of players. The dual polynomial for OR of approximate degree $\Theta(\sqrt{n})$ is combined with an inductive analysis of the generalized discrepancy.

Key unstated prerequisites needed before this node is ready for formalization:

- Generalized discrepancy for number-on-forehead protocols.
- Dual polynomials witnessing approximate degree $\Omega(\sqrt{n})$ of OR.

## Depends on

- [Randomized communication complexity of disjointness](../randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Proof depends on

- [Randomized communication complexity of disjointness](../randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Sources

- A. A. Sherstov, "The multiparty communication complexity of set disjointness", SIAM Journal on Computing 45(4) (2016), 1450–1489, [doi:10.1137/120891587](https://doi.org/10.1137/120891587) (main theorem, stated in the abstract and Section 1).
