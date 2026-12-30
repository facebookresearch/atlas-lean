# A cusp form that keeps its level when rescaled by a prime outside the level is zero

Let $N\ge1$ and $k$ be integers and let $p$ be a prime with $p\nmid N$. Let $h$ be a cusp form of weight $k$ for $\Gamma_1(N)$. The rescaled function $h_p(\tau)=h(p\tau)$ is a cusp form of weight $k$ for the smaller group $\Gamma_1(pN)$.

If $h_p$ is even a cusp form for $\Gamma_1(N)$, that is, if

$$
h(p\,\gamma\tau)=(c\tau+d)^k\,h(p\tau)\qquad\text{for all }\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_1(N)
$$

and all $\tau$ in the upper half-plane, then $h=0$.

## Depends on

- [Rescaling a modular form for `Γ₁`](../eisenstein-series-and-eisenstein-congruences/eisenstein-series/rescale-gamma1.md)

## Proof depends on

- [Slash action of the rescaling matrix](slash-hecke-diag-matrix-apply.md), for $h_p$ as a multiple of $h|_k\operatorname{diag}(p,1)$
- [Nonzero modular forms have a nonzero leading coefficient at each cusp](../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/exists-tendsto-slash-div-q-param-pow-of.md)
- [Reduction mod $p$ maps $\Gamma(N)$ onto $\mathrm{SL}(2,\mathbb Z/p\mathbb Z)$ when $p$ does not divide $N$](../../modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/exists-mem-gamma-map-eq-of-not-dvd.md)

## Expansion

The linked page on rescaling gives $h_p$ as a modular form for $\Gamma_1(pN)$; that it is a cusp form needs its behaviour at every cusp, where $\operatorname{diag}(p,1)\sigma$ is a matrix of $\mathrm{SL}_2(\mathbb Z)$ times an upper triangular one. For the second claim, a good expansion defines the order of vanishing of $h|_k\gamma$ at $i\infty$ for $\gamma\in\mathrm{SL}_2(\mathbb Z)$, sums it over the cosets $\Gamma_1(N)\backslash\mathrm{SL}_2(\mathbb Z)$, and compares the sums for $h$ and $h_p$ in two ways, with representatives whose lower left entry, respectively lower right entry, is divisible by $p$.

## Sources

- F. Diamond and J. Shurman, [*A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9), Graduate Texts in Mathematics 228, Springer, 2005, §5.6: background for the rescaling maps between levels.

The statement and its proof are derived here.
