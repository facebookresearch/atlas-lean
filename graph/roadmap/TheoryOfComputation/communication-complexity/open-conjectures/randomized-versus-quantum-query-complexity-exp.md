# Optimal exponent relating randomized and quantum query complexity

For total Boolean functions, bounded-error randomized query complexity is at most the fourth power of bounded-error quantum query complexity, and cubic separations are known. The open question asks whether the least universal exponent is $3$, $4$, or strictly between them.

For $n \ge 1$ and a total function $f : \{0,1\}^n \to \{0,1\}$, let $R(f)$ be the least worst-case number of queries of a randomized decision tree that outputs $f(x)$ with probability at least $2/3$ on every input $x$, and let $Q(f)$ be the bounded-error quantum query complexity: the least number of queries to the bit oracle $|i, b\rangle \mapsto |i, b \oplus x_i\rangle$ made by a quantum query algorithm that outputs $f(x)$ with probability at least $2/3$ on every input $x$. Set

$$
\alpha^{*} = \inf\bigl\{\alpha \ge 0 : \exists\, C < \infty\ \ \forall n \ge 1\ \ \forall f : \{0,1\}^n \to \{0,1\},\ \ R(f) \le C\,(1 + Q(f))^{\alpha}\bigr\}.
$$

**Question.** Determine $\alpha^{*}$, which is known to satisfy $3 \le \alpha^{*} \le 4$. Is $\alpha^{*} = 3$ or $\alpha^{*} = 4$?

The term $1 + Q(f)$ makes the inequality meaningful for constant functions. The functions are total: for partial functions, whose domain is a proper subset of $\{0,1\}^n$, exponential separations exist and the question is different.

## Depends on

- [Decision-tree depth and degree of a Boolean function](../query-and-communication-measures/decision-tree-depth-and-degree-of-a-boolean.md)
- [Bounded-error query complexity](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-complexity.md)

## Proof depends on

None.

## What would settle it

A proof that $R(f) \le C(1 + Q(f))^{3+\varepsilon}$ for every $\varepsilon > 0$ and all total $f$ gives $\alpha^{*} = 3$. A family of total functions with $R(f) \ge Q(f)^{4-o(1)}$ and unbounded $Q(f)$ gives $\alpha^{*} = 4$. Any intermediate value needs matching constructions and simulations.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Aaronson, Ben-David, Kothari, Rao and Tal proved $D(f) = O(Q(f)^4)$ for total functions, hence $R(f) = O(Q(f)^4)$, and their table of known relations lists the randomized versus quantum gap as between cubic and quartic. The cubic lower bound combines the optimal partial-function separations of Bansal and Sinha and of Sherstov, Storozhenko and Wu with the cheat-sheet framework of Aaronson, Ben-David and Kothari.

## Sources

- S. Aaronson, S. Ben-David, R. Kothari, S. Rao and A. Tal, "Degree vs. approximate degree and quantum implications of Huang's sensitivity theorem", STOC 2021; [arXiv:2010.12629](https://arxiv.org/abs/2010.12629).
- S. Aaronson, S. Ben-David and R. Kothari, "Separations in query complexity using cheat sheets", STOC 2016; [arXiv:1511.01937](https://arxiv.org/abs/1511.01937).
- N. Bansal and M. Sinha, "k-Forrelation optimally separates quantum and classical query complexity", STOC 2021; arXiv:2008.07003v2.
- A. A. Sherstov, A. A. Storozhenko and P. Wu, "An optimal separation of randomized and quantum query complexity", STOC 2021; [author's copy](http://web.cs.ucla.edu/~sherstov/pdf/quantum-classical-query.pdf).
