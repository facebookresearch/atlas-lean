# Paturi–Simon: unbounded-error communication equals log sign-rank

Paturi and Simon characterized unbounded-error probabilistic communication complexity exactly by the logarithm of the sign-rank of the communication matrix.

**Theorem (Paturi–Simon, 1986).** For a sign matrix $M \in \{-1, 1\}^{X \times Y}$ let $\mathrm{rank}_{\pm}(M)$ be the least rank of a real matrix $A$ with $\mathrm{sign}(A_{xy}) = M_{xy}$ for all $x, y$, and let $U(M)$ be the least cost of a private-coin protocol that outputs $M_{xy}$ with probability strictly greater than $1/2$ on every input. Then $U(M) = \log_2 \mathrm{rank}_{\pm}(M) + O(1)$, where the $O(1)$ term is bounded in absolute value by an absolute constant.

## Expansion

Upper bound: a sign representation $A = \sum_{i \le r} u_i v_i^{\mathsf T}$ gives a protocol in which Alice samples a coordinate $i$ with probability proportional to $|u_i(x)|$ and sends it together with its sign, and Bob outputs a biased bit depending on $v_i(y)$; the bias has the sign of $A_{xy}$. Lower bound: a private-coin protocol with $c$ bits has acceptance probability $\sum_{\tau} a_\tau(x) b_\tau(y)$ over at most $2^c$ transcripts, a matrix of rank at most $2^c$ whose shift by $1/2$ sign-represents $M$; a dimension argument for arrangements of hyperplanes removes the shift.

Key unstated prerequisites needed before this node is ready for formalization:

- Sign-rank of a sign matrix.
- Private-coin unbounded-error protocols and their transcript decomposition.

## Depends on

- [Newman's theorem](../randomized-communication-protocols/newman-private-coins.md)

## Proof depends on

- [Newman's theorem](../randomized-communication-protocols/newman-private-coins.md)

## Sources

- R. Paturi and J. Simon, "Probabilistic communication complexity", Journal of Computer and System Sciences 33(1) (1986), 106–123, [doi:10.1016/0022-0000(86)90046-2](https://doi.org/10.1016/0022-0000%2886%2990046-2) (main theorem, stated in the abstract and Section 1).
