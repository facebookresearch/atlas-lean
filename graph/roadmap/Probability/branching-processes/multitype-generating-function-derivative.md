# Inward derivatives of multitype offspring generating functions at one

Let $K\ge 1$. For each type $i\in\{1,\ldots,K\}$ let $X^{(i)}$ be a
random vector of offspring counts in $\mathbb N^K$. Suppose the mean
matrix $M$ has finite entries $m_{ij}=\mathbb E X^{(i)}_j$. Write
$F_i(s)=\mathbb E[\prod_{j=1}^K s_j^{X^{(i)}_j}]$ on $[0,1]^K$, with
$0^0=1$, and let $\mathbf 1$ be the vector of ones.

For every $u\in[0,\infty)^K$ and every type $i$, the
[difference](multitype-generating-function-bound.md)
$D_i(h)=1-F_i(\mathbf 1-h)$ satisfies

$$
\lim_{t\downarrow 0}\frac{D_i(tu)}{t}=(Mu)_i.
$$

Here $t>0$ is small enough that $tu\in[0,1]^K$. For $u=0$ the quotient
is identically zero. No second moment assumption is needed.

## Depends on

- [Multitype offspring generating function](galton-watson-process/gen-fun.md)
- [Mean matrix of a multitype Galton–Watson process](galton-watson-process/mean-matrix.md)
- [The difference from one and its sharp mean bound](multitype-generating-function-bound.md)

## Proof depends on

- [Sharp mean bound](multitype-generating-function-bound.md) for a deterministic offspring vector
- [Dominated convergence along a countably generated filter](../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

The two steps are the limit for a fixed vector of offspring counts and
an integrable bound on the difference quotients uniform in small positive
$t$.

## Sources

The directional limit is derived here.
