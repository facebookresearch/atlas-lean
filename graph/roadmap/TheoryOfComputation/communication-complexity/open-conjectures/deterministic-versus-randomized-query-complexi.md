# Optimal exponent relating deterministic and randomized query complexity

For total Boolean functions, deterministic query complexity is bounded by a polynomial in bounded-error randomized query complexity. The open question asks for the least exponent that holds universally; it lies between $2$ and $3$, and whether $D(f)=O(R(f)^{2+o(1)})$ holds for every total $f$ is unknown.

For $n \ge 1$ and a total function $f : \{0,1\}^n \to \{0,1\}$, let $D(f)$ be the least depth of a deterministic decision tree computing $f$. A randomized decision tree is a probability distribution over deterministic decision trees; its depth is the largest depth of a tree in its support, and it computes $f$ with error $1/3$ if for every $x \in \{0,1\}^n$ the tree drawn from the distribution outputs $f(x)$ with probability at least $2/3$. Let $R(f)$ be the least depth of such a randomized decision tree. Set

$$
\beta^{*} = \inf\bigl\{\beta \ge 0 : \exists\, C < \infty\ \ \forall n \ge 1\ \ \forall f : \{0,1\}^n \to \{0,1\},\ \ D(f) \le C\,(1 + R(f))^{\beta}\bigr\}.
$$

**Question.** Determine $\beta^{*}$. In particular, does $\beta^{*} = 2$ hold?

The term $1 + R(f)$ makes the inequality meaningful for constant functions, where $D(f) = R(f) = 0$. Replacing the error $1/3$ by any fixed error in $(0, 1/2)$ changes $R(f)$ by at most a constant factor (repeat and take a majority vote), so $\beta^{*}$ does not depend on that choice.

## Depends on

- [Decision-tree depth and degree of a Boolean function](../query-and-communication-measures/decision-tree-depth-and-degree-of-a-boolean.md)

## Proof depends on

None.

## What would settle it

A proof that for every $\varepsilon > 0$ there is $C$ with $D(f) \le C(1 + R(f))^{2+\varepsilon}$ for all total $f$ shows $\beta^{*} = 2$. A family of total functions with $D(f) \ge R(f)^{2+c}$ for a fixed $c > 0$ and unbounded $R(f)$ shows $\beta^{*} > 2$; determining $\beta^{*}$ exactly requires matching bounds of both kinds.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Nisan proved $D(f) = O(R(f)^3)$ for every total $f$, so $\beta^{*} \le 3$. Ambainis, Balodis, Belovs, Lee, Santha and Smotrovs constructed total functions based on pointer functions with $D(f) = \widetilde{\Omega}(R(f)^2)$, so $\beta^{*} \ge 2$; the table of known relations in Aaronson, Ben-David, Kothari, Rao and Tal lists the deterministic versus randomized gap as between these two exponents. A December 2026 preprint by Kothari claims the upper bound $D(f) = O(R(f)^{2.943})$, obtained from the claimed degree bound $\deg(f) = O(R(f)^{1.943})$; it is unrefereed in the version cited.

## Sources

- N. Nisan, "CREW PRAMs and decision trees", *SIAM Journal on Computing* 20 (1991), [https://epubs.siam.org/doi/10.1137/0220062](https://epubs.siam.org/doi/10.1137/0220062).
- A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha and J. Smotrovs, "Separations in query complexity based on pointer functions", *Journal of the ACM* 64 (2017), [https://doi.org/10.1145/3106234](https://doi.org/10.1145/3106234); preprint arXiv:1506.04719v1.
- S. Aaronson, S. Ben-David, R. Kothari, S. Rao and A. Tal, "Degree vs. approximate degree and quantum implications of Huang's sensitivity theorem", STOC 2021; [arXiv:2010.12629](https://arxiv.org/abs/2010.12629).
- R. Kothari, "Deterministic vs. randomized query complexity", preprint, [arXiv:2612.04325v1](https://arxiv.org/abs/2612.04325v1). The source is an unrefereed preprint.
