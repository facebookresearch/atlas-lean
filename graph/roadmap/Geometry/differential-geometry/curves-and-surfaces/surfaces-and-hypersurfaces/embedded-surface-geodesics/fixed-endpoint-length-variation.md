# First variation of length at a regular path

Let $S\subset\mathbb R^3$ be a smooth embedded surface without boundary, let $a<b$, and let $(s,t)\mapsto c_s(t)$ be a smooth map from $(-\epsilon,\epsilon)\times[a,b]$ into $S$, where $\epsilon>0$. Suppose the endpoints are independent of $s$ and $c=c_0$ satisfies $|c'(t)|>0$ for every $t\in[a,b]$. Write $V(t)=\left.\partial_s c_s(t)\right|_{s=0}\in T_{c(t)}S$. For $L(d)=\int_a^b |d'(t)|\,dt$, with Euclidean norm and inner product, the first variation is

$$
\left.\frac{d}{ds}L(c_s)\right|_{s=0}=\int_a^b\left\langle\frac{c'(t)}{|c'(t)|},V'(t)\right\rangle\,dt=-\int_a^b\left\langle\left(\frac{c'}{|c'|}\right)'(t),V(t)\right\rangle\,dt.
$$

At constant speed $|c'(t)|=v>0$, the same formula reads $\left.\frac{d}{ds}L(c_s)\right|_{s=0}=\frac1v\left.\frac{d}{ds}E(c_s)\right|_{s=0}$, where $E(d)=\tfrac12\int_a^b |d'(t)|^2\,dt$.

## Depends on

- [Tangent vectors of a surface](../smooth-embedded-surface-patches/tangent-vectors.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [First variation of fixed-endpoint energy](fixed-endpoint-energy-variation.md)

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, §2.2.4, equation (2.17) and proof of Theorem 2.17, pp. 92–94; the norm derivative and constant-speed specialization on p. 94, with the endpoint integration by parts used on p. 93.
