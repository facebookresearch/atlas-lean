# New-denominator fractions become rare on average along some sequence (representability form)

Some strictly increasing sequence $n_0 < n_1 < \cdots$ of positive integers has
$\frac1N \sum_{k < N} \varphi_A(k)/n_k \to 0$ as $N \to \infty$, where for a sequence
$n_0, n_1, \dots$ of positive integers and a natural number $k$, $\varphi_A(k)$ is the number
of $m \in \{1, \dots, n_k\}$ such that $m/n_k$ cannot be written with denominator $n_j$ for any
$j < k$: the reduced denominator $n_k/\gcd(m, n_k)$ divides no $n_j$ with $j < k$.

This proves [Erdős Problem 1000](new-fraction-average-tends-to-zero.md) in the original
representability formulation of Erdős's paper (the definition preceding (20)) (not read;
unverified).

## Sources

- T. F. Bloom, Erdős Problems, Problem #1000, https://www.erdosproblems.com/1000 (page read 10 December 2026; states the problem with the reduced denominator required to differ from every earlier $n_j$, not in the representability formulation used here; notes that Haight proved that such a sequence exists, contrary to Erdős's expectation).
- P. Erdős, Problems and results on diophantine approximations, Compositio Math. 16 (1964), 52–65, definition preceding (20), https://www.numdam.org/item/CM_1964__16__52_0/.
