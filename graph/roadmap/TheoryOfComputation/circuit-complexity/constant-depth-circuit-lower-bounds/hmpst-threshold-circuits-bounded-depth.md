# Hajnal–Maass–Pudlák–Szegedy–Turán: inner product needs exponential depth-two threshold circuits

Hajnal, Maass, Pudlák, Szegedy and Turán proved that inner product modulo two needs exponential size for depth-two threshold circuits with small weights, while depth three suffices with polynomial size.

**Theorem (Hajnal–Maass–Pudlák–Szegedy–Turán, 1993).** Let $\mathrm{IP}_n(x, y) = \sum_{i=1}^n x_i y_i \bmod 2$ for $x, y \in \{0,1\}^n$. Every depth-two circuit of linear threshold gates whose integer weights have absolute value at most $w$ and that computes $\mathrm{IP}_n$ has $2^{\Omega(n)}/\mathrm{poly}(w)$ gates; in particular polynomially bounded weights force size $2^{\Omega(n)}$. On the other hand $\mathrm{IP}_n$ has depth-three threshold circuits of polynomial size with polynomially bounded weights.

## Expansion

A threshold gate with weights bounded by $w$ over a layer of $s$ threshold gates is a weighted majority of the bottom gates; the authors show that the output then correlates at least $1/\mathrm{poly}(s w)$ with one bottom gate under the uniform distribution on $(x, y)$. Each bottom threshold gate is a union of few rectangles in the two-party matrix of $\mathrm{IP}_n$ up to small error, and the discrepancy of the inner product matrix on rectangles is $2^{-n/2}$, so the correlation is exponentially small.

Key unstated prerequisites needed before this node is ready for formalization:

- Discrepancy of the inner product function under the uniform distribution.
- Correlation lemma: a weighted majority of gates correlates with one of them.

## Depends on

- [Discrepancy lower bound for inner product](../../communication-complexity/query-and-communication-measures/discrepancy-lower-bound-for-inner-product.md)

## Proof depends on

- [Discrepancy lower bound for inner product](../../communication-complexity/query-and-communication-measures/discrepancy-lower-bound-for-inner-product.md)

## Sources

- A. Hajnal, W. Maass, P. Pudlák, M. Szegedy and G. Turán, "Threshold circuits of bounded depth", Journal of Computer and System Sciences 46(2) (1993), 129–154, [doi:10.1016/0022-0000(93)90001-D](https://doi.org/10.1016/0022-0000%2893%2990001-D) (main theorem, stated in the abstract and Section 1).
