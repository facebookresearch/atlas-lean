# First variation of fixed-endpoint energy

Let $S\subset\mathbb R^3$ be a smooth embedded surface without boundary, let $a<b$, and let $(s,t)\mapsto c_s(t)$ be a smooth map from $(-\epsilon,\epsilon)\times[a,b]$ into $S$, where $\epsilon>0$. Suppose $c_s(a)$ and $c_s(b)$ are independent of $s$. Write $c=c_0$ and $V(t)=\left.\partial_s c_s(t)\right|_{s=0}$. Then $V(t)\in T_{c(t)}S$ and $V(a)=V(b)=0$. For the energy $E(d)=\tfrac12\int_a^b |d'(t)|^2\,dt$, using the Euclidean norm and inner product,

$$
\left.\frac{d}{ds}E(c_s)\right|_{s=0}=-\int_a^b\langle c''(t),V(t)\rangle\,dt.
$$

## Depends on

- [Tangent vectors of a surface](../smooth-embedded-surface-patches/tangent-vectors.md)

## Proof depends on

None.

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, §§2.2.3–2.2.4, pp. 91–93, proof of Theorem 2.17, first displayed energy variation.
