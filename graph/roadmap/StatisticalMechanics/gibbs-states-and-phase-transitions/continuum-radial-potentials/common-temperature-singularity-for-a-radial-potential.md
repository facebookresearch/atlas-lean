# A divergent-core radial potential has a common temperature singularity

There exist a radial potential $\phi:\mathbb R\to\mathbb R$, a finite real function $f(\beta,\rho)$, a nonempty open interval $I\subset(0,\infty)$, and $\beta_c\in(1/2,3/2)$ with the following properties. The interaction at displacement $x$ is $\phi(|x|)$ for $x\ne0$ and $+\infty$ at collision, and this extended-real interaction is measurable. The potential is bounded above and below on each compact interval of positive radii, tends to $+\infty$ as $r\downarrow0$, and is bounded above by a negative constant on some closed interval $[r_1,r_2]$ with $0<r_1<r_2$. Its tail satisfies $\int_R^\infty r^2|\phi(r)|\,dr<\infty$ for some $R>0$, and $\phi(r)=o(r^{-3})$ as $r\to\infty$. For some $B$ its total pair energy is at least $-BN$ for every $N$-particle configuration.

Let $Z=1$ for zero particles and otherwise $N!^{-1}\int e^{-\beta E_N}$ over the product of centered cubes $[-L/2,L/2]^3$, with Boltzmann weight zero at configurations of energy $+\infty$. For every $\beta,\rho>0$, as $L\to\infty$ with $N=\lfloor\rho L^3\rfloor$,

$$L^{-3}\log Z\longrightarrow-\beta f(\beta,\rho).$$

For every $\rho\in I$ there are finite left and right derivatives of $f(\cdot,\rho)$ at the same $\beta_c$, and

$$D^-_\beta f(\beta_c,\rho)>D^+_\beta f(\beta_c,\rho).$$

He, Jauslin, Lebowitz and Peled (2026, abstract) proved a phase transition, in dimension $d>1$, for a continuum particle system whose pair potential contains a modified attractive Kac potential built on a partition of space into cubes, and wrote: "Previous results on phase transitions in continuum systems with stable potentials required the use of unphysical four-body interactions or special symmetries between the liquid and vapor." The statement here concerns one radial pair potential with a divergent repulsive core. A proof of the statement here has been claimed in an OpenAI preprint, "A continuum temperature singularity for a radial pair potential" (24 September 2026).

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Proof depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md)
- [Physical Kac attractions converge to the quadratic pressure transform](physical-kac-approximation.md)
- [The ideal pressure has three separated groups of supporting slopes](initial-triple-of-supporting-slopes.md)
- [Three separated supporting-gradient groups persist under a small attraction](persistence-of-three-supporting-gradient-groups.md)

## Sources

- Formal development at openai/math commit `3344da59`: the comparator [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumTransition.lean#L47-L60), its proof [`OAI.ContinuumTemperature.main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/Main.lean#L21-L59), and the limiting support ball from [`ConstructionData.limit_support_ball`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/ConstructionLimit.lean#L60-L77). The [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumTransition.json) permits only `propext`, `Quot.sound`, and `Classical.choice`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/228.md).
- Q. He, I. Jauslin, J. Lebowitz and R. Peled, *Liquid–vapor transition in a model of a continuum particle system with finite-range modified Kac pair potential*, Communications in Mathematical Physics 407 (2026), no. 11, 240, <https://doi.org/10.1007/s00220-026-05735-w>: abstract; read in the arXiv version, <https://arxiv.org/abs/2510.24825v1>.
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Theorem 1.1 and Section 6, especially equations (6.6)–(6.11), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
