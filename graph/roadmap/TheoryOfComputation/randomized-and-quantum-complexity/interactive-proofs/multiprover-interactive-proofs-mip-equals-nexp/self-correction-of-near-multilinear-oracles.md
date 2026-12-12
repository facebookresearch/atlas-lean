# Random-line self-correction of a near-multilinear oracle

Let $\mathbb F$ be a finite field, let $n\ge 1$, and let $\pi:\mathbb F^n\to\mathbb F$ agree with a multilinear polynomial $g$ outside at most an $\eta$ fraction of $\mathbb F^n$.

The polynomial $g$ is unique whenever

$$
2\eta < 1-\frac{n}{|\mathbb F|}.
$$

Moreover, fix $x\in\mathbb F^n$ and distinct nonzero $t_1,\ldots,t_{n+1}\in\mathbb F$. Choose $r\in\mathbb F^n$ uniformly, query $\pi(x+t_jr)$ for every $j$, interpolate the polynomial $q$ of degree at most $n$ through those $n+1$ values, and return $q(0)$. This returns $g(x)$ with probability at least $1-(n+1)\eta$.

Indeed, two multilinear polynomials that both $\eta$-approximate $\pi$ agree on more than an $n/|\mathbb F|$ fraction of the space, so their difference is zero by the Schwartz bound. For self-correction, each $x+t_jr$ is uniform; with probability at least $1-(n+1)\eta$ every query equals $g(x+t_jr)$. On that event, interpolation recovers the degree-at-most-$n$ polynomial $T\mapsto g(x+Tr)$, whose value at zero is $g(x)$.

## Depends on

- [Multilinear functions and the multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/multilinear-functions-and-the-multilinearity-test.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Proof depends on

- [Multilinear functions and the multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/multilinear-functions-and-the-multilinearity-test.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Remark 3.7 and Section 6.3, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
