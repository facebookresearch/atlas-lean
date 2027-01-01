# Area interaction after removing one species

In the free planar Widom–Rowlinson gas with exclusion distance $R>0$ and
common activity $z>0$ in a bounded measurable region $\Lambda$, fix the
$A$ positions $x_1,\ldots,x_m$. Set

$$
V(x)=\Lambda\setminus\bigcup_{i=1}^m B(x_i,R),
\qquad B(u,R)=\{v\in\mathbb R^2:\|u-v\|_2<R\}.
$$

The marginal weight for these positions in the grand partition function is

$$
\frac{z^m}{m!}\exp\bigl(z|V(x)|\bigr)\,dx_1\cdots dx_m,
$$

where $|\cdot|$ denotes area and $V(\varnothing)=\Lambda$. This is the
one-species area interaction: the covered area is measured **inside** $\Lambda$.

## Depends on

- [Free Widom–Rowlinson gas](widom-rowlinson-free-gas.md): unnormalized weights, including the empty configuration.

## Proof depends on

- [Poisson counts](../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md): the void probability on the excluded set.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), p. 14, (16); §4.3, p. 20, (24)–(25) and the hard-core specialization; §4.4, pp. 21–22 (conditional Poisson law under free boundary). The weight here retains the free-gas factor $e^{z|\Lambda|}$ rather than absorbing it into the normalizer.
- D. Dereudre, [*Introduction to the theory of Gibbs point processes*](https://arxiv.org/pdf/1701.08105v2), mini-course (2018), §2.8, p. 31, proof of Lemma 4 (the same void factor with a separate boundary restriction on the retained species).
