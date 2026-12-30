# A sharp mean bound for multitype offspring generating functions

Let $K\ge 1$. For each parent type $i\in\{1,\ldots,K\}$, let $X^{(i)}$
have a probability law on $\mathbb N^K$, where $X^{(i)}_j$ counts the
children of type $j$. Assume every entry $m_{ij}=\mathbb E X^{(i)}_j$
of the mean matrix $M$ is finite. Write

$$
F_i(s)=\mathbb E\!\left[\prod_{j=1}^K s_j^{X^{(i)}_j}\right]
\qquad (s\in[0,1]^K),
$$

with $0^0=1$. Let $\mathbf 1$ be the vector of ones. For every
$h\in[0,1]^K$ and every $i$, the difference $D_i(h)=1-F_i(\mathbf 1-h)$
satisfies

$$
0\le D_i(h)\le (Mh)_i.
$$

Equality in the upper bound holds if and only if
$\sum_{j:\,h_j>0} X^{(i)}_j\le 1$ almost surely. This counts children
with multiplicity, even when they have the same type. For $h=0$ the
sum is empty and both bounds are equalities.

## Depends on

- [Multitype offspring generating function](galton-watson-process/gen-fun.md)
- [Mean matrix of a multitype Galton–Watson process](galton-watson-process/mean-matrix.md)

## Proof depends on

- [A nonnegative function with integral zero vanishes almost everywhere](../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Expansion

The equality case requires a bound for each finite offspring vector,
including the empty family, and a criterion for equality after averaging
over the offspring law.

## Sources

The bound and its equality criterion are derived here.
