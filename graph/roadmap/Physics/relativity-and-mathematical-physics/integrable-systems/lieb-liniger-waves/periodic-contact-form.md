# Contact form for bosons on a ring

Let $N\ge 2$ be an integer and $L,c>0$. Use units $\hbar=2m=1$. In the permutation-invariant subspace of complex $L^2((0,L)^N)$, the repulsive Lieb–Liniger form has formal Hamiltonian

$$
-\sum_{j=1}^N\partial_{x_j}^2+2c\sum_{1\le a<b\le N}\delta(x_a-x_b).
$$

Its domain consists of symmetric functions in $H^1$ on each ordering chamber, with matching traces on the two sides of each coincidence face and equal traces at $x_j=0,L$ for each $j$. Here $H^1$ requires square-integrable first weak derivatives. The quadratic form is

$$
Q[\psi]=\sum_{j=1}^N\int_{(0,L)^N}|\partial_{x_j}\psi|^2\,dx
+2c\sum_{a<b}\int_{(0,L)^{N-1}}\left|\operatorname{Tr}_{ab}\psi\right|^2\,dx_{\widehat b}.
$$

Here $\operatorname{Tr}_{ab}\psi$ is the common trace at $x_b=x_a$. Integrate in all coordinates except $x_b$, with ordinary product Lebesgue measure, not hypersurface measure.

## Depends on

- [Delta distribution](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)

## Sources

- M. Takahashi, [*Thermodynamical Bethe Ansatz and Condensed Matter*](https://arxiv.org/pdf/cond-mat/9708087v1), lecture notes, arXiv:cond-mat/9708087v1 (1997), part 2, §1, (1).
- J. Bolte and J. Kerner, [*Quantum graphs with two-particle contact interactions*](https://arxiv.org/pdf/1207.5648v1), J. Phys. A 46 (2013), 045207, arXiv:1207.5648v1, pp. 14–15, (4.20)–(4.26), one edge with equal endpoint traces, zero vertex term and constant interaction $2c$.
- J. Bolte and J. Kerner, [*Many-Particle Quantum Graphs: A Review*](https://arxiv.org/pdf/1805.00725v1), in *Discrete and Continuous Models in the Theory of Networks* (2020), 29–66, arXiv:1805.00725v1, §3.3, (3.19)–(3.22), and p. 16 on periodic endpoints.
