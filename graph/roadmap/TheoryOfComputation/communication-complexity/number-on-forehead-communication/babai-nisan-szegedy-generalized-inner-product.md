# Babai–Nisan–Szegedy: multiparty lower bound for generalized inner product

Babai, Nisan and Szegedy proved a number-on-forehead lower bound for generalized inner product by bounding its discrepancy on cylinder intersections, with applications to logspace pseudorandomness.

**Theorem (Babai–Nisan–Szegedy, 1992).** For $k \ge 2$ and $x_1, \dots, x_k \in \{0,1\}^n$ let $\mathrm{GIP}_{k,n}(x_1, \dots, x_k) = \sum_{j=1}^{n} \prod_{i=1}^{k} x_{i,j} \bmod 2$. In the $k$-party number-on-forehead model, the randomized communication complexity of $\mathrm{GIP}_{k,n}$ with error $1/3$ is $\Omega(n / 4^k)$. More precisely, the discrepancy of $\mathrm{GIP}_{k,n}$ under the uniform distribution on cylinder intersections is at most $\exp(-\Omega(n/4^k))$.

## Expansion

Bound the correlation of $(-1)^{\mathrm{GIP}}$ with any cylinder intersection by repeated Cauchy–Schwarz, once per player, which removes one cylinder at a time and leaves an expectation over $2^k$ copies of the inputs; for $\mathrm{GIP}$ this expectation factors over coordinates and equals $(1 - 2^{-k+1})^{n}$-type quantities. Discrepancy lower bounds randomized complexity by the standard averaging argument. The authors apply the bound to construct pseudorandom generators for logspace and time–space tradeoffs.

Key unstated prerequisites needed before this node is ready for formalization:

- Discrepancy of a function on cylinder intersections and its relation to randomized communication complexity.
- The box norm (Gowers-type) bound obtained by iterated Cauchy–Schwarz.

## Depends on

- [Discrepancy lower bound for inner product](../query-and-communication-measures/discrepancy-lower-bound-for-inner-product.md)

## Proof depends on

- [Discrepancy lower bound for inner product](../query-and-communication-measures/discrepancy-lower-bound-for-inner-product.md)

## Sources

- L. Babai, N. Nisan and M. Szegedy, "Multiparty protocols, pseudorandom generators for logspace, and time–space trade-offs", Journal of Computer and System Sciences 45(2) (1992), 204–232, [doi:10.1016/0022-0000(92)90047-M](https://doi.org/10.1016/0022-0000%2892%2990047-M) (main theorem, stated in the abstract and Section 1).
