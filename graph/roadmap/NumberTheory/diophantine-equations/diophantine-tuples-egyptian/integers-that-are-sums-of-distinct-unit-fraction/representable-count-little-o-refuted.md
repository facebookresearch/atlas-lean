# Integers that are sums of distinct unit fractions are not o(log N) in number

The number $F(N)$
of positive integers that are sums of distinct unit fractions with denominators in
$\{1, \ldots, N\}$ is not $o(\log N)$ as $N \to \infty$. This refutes
[Erdős Problem 309, second question](representable-count-little-o.md).

## Sources

- T. F. Bloom, Erdős Problem #309, <https://www.erdosproblems.com/309> (page read 10 December 2026; notes the trivial bound $F(N) \le \log N + O(1)$, Yokota's (1997) bound $F(N) \ge \log N - O(\log\log N)$ and Croot's (1999) representation result).
- P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory (1980).
- H. Yokota, On number of integers representable as sums of unit fractions, Canad. Math. Bull. 33 (1990), §1, p. 235, <https://doi.org/10.4153/CMB-1990-037-0> (states that the set of such sums, $0$ included, has at least $(1/2 - \varepsilon(N)) \log N$ elements, with $\varepsilon(N) = \log \log N / \log N$).
- H. Yokota, On number of integers representable as a sum of unit fractions. II, J. Number Theory (1997), 162-169.
- E. S. Croot III, On some questions of Erdős and Graham about Egyptian fractions, Mathematika (1999), 359-372.
