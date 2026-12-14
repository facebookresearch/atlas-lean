# A bounded radial potential with a free-energy corner at fixed density, as a statement

Let $M(L)$ be the largest number of points in $[0,L]^3$ whose pairwise distances are at least $1$, and set

$$
p=\lim_{L\to\infty}\frac{M(L)}{L^3}.
$$

For a radial pair potential $\phi$, define

$$
E_N(x_1,\ldots,x_N)=\sum_{1\leq i<j\leq N}\phi(|x_i-x_j|)
$$

and

$$
Z(L,N,\beta)=\frac{1}{N!}\int_{([0,L]^3)^N}e^{-\beta E_N(x)}\,dx.
$$

There exist $p>0$, a bounded continuous radial $\phi$, constants $B,C>0$, a function $f:(0,\infty)\to\mathbb R$, and $\beta_c\in[7/8,9/8]$ such that $M(L)/L^3\to p$,

$$
E_N(x)\geq-BN
$$

for every finite configuration,

$$
|\phi(r)|\leq Cr^{-3-1/32}\qquad(r\geq1),
$$

and, at the fixed density $\rho=5p/3$,

$$
-\frac{\log Z(L,\lfloor\rho L^3\rfloor,\beta)}{\beta L^3}\longrightarrow f(\beta)
$$

for every $\beta>0$. The finite one-sided derivatives at $\beta_c$ satisfy

$$
f'_+(\beta_c)<f'_-(\beta_c),
$$

so $f$ is not differentiable at $\beta_c$.

He, Jauslin, Lebowitz and Peled (2026, abstract) proved a phase transition, in dimension $d>1$, for a continuum particle system whose pair potential contains a modified attractive Kac potential built on a partition of space into cubes, and wrote: “Previous results on phase transitions in continuum systems with stable potentials required the use of unphysical four-body interactions or special symmetries between the liquid and vapor.” The statement here concerns one bounded continuous radial pair potential with an algebraic tail, at one density.

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)
- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)
- [Multiscale bounded radial potential with a common free-energy corner](multiscale-bounded-radial-potential-with-a-common-free-energy-corner.md)

## Proof depends on

- [Multiscale bounded radial potential with a common free-energy corner](multiscale-bounded-radial-potential-with-a-common-free-energy-corner.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: [`OAI.RadialTransition.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/Main.lean#L53-L99), whose checked statement gives precisely the packing limit, boundedness, continuity, stability, algebraic decay, canonical limit and strict corner above.
- [Comparator challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialTransition.lean#L57-L64) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialTransition.json), which permits only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/228.md).
- Q. He, I. Jauslin, J. Lebowitz and R. Peled, *Liquid–vapor transition in a model of a continuum particle system with finite-range modified Kac pair potential*, Communications in Mathematical Physics 407 (2026), no. 11, 240, <https://doi.org/10.1007/s00220-026-05735-w>: abstract; read in the arXiv version, <https://arxiv.org/abs/2510.24825v1>.
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). This is an unrefereed preprint and is cited only beside the checked Lean theorem.
