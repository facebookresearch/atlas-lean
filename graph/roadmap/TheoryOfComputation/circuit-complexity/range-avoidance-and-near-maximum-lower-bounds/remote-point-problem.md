# The remote point problem

For a circuit class $\mathcal{C}$ and $0 < \delta < \frac{1}{2}$, the **$\delta$-remote point problem** for $\mathcal{C}$ is: given a $\mathcal{C}$-circuit $C : \{0,1\}^n \to \{0,1\}^{\ell}$ with $\ell > n$, find $y \in \{0,1\}^{\ell}$ such that

$$
\operatorname{dist}\bigl(y, C(x)\bigr) \ge \delta \ell \quad \text{for every } x \in \{0,1\}^n.
$$

For $\ell \ge n/(1 - H_2(\delta)) + 1$, a solution exists. Here $H_2$ is binary entropy in bits. This sufficient stretch bound is derived here by counting Hamming balls.

## Expansion

Statement prerequisites:

- [The range avoidance problem Avoid and its restriction C-Avoid to a circuit class](../../complexity-classes/tfnp-hierarchies-and-avoidance/range-avoidance-and-explicit-constructions/range-avoidance-problem.md)

## Remarks

The source's version. Chen, Huang, Li and Ren (ECCC TR23-072, §1.1.2, immediately after Problem 1.5) note that, by a Chernoff bound, a random string of length $\ell$ solves Remote-Point with high probability once the error parameter is bounded away from $\tfrac12$ in this way, for an absolute constant $c > 0$ (the source's condition is $\delta < \tfrac12 - c\sqrt{n/\ell}$).

## Sources

- Y. Chen, Y. Huang, J. Li and H. Ren, "Range avoidance, remote point, and hard partial truth tables via satisfying-pairs algorithms", STOC 2023, ECCC TR23-072, §1.1.2, Problem 1.5 and the following paragraph (remote-point problem and Chernoff bound only).
