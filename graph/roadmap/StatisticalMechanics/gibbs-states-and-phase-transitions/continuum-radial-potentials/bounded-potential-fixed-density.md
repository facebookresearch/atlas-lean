# A bounded radial potential with a free-energy corner at fixed density, as a statement

Use the packing constant and bounded-potential canonical model from [the stable radial family and its thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md). This is the statement that there are $p>0$ with $M(L)/L^3\to p$, a bounded continuous $\phi$ with stability bound $E_N\ge-BN$ and tail bound $|\phi(r)|\le C r^{-3-1/32}$ ($B,C>0$, $r\ge1$), a real function $f$, and $\beta_c\in[7/8,9/8]$ such that, at the single density $\rho=5p/3$, the limit $-\log Z(L,\lfloor\rho L^3\rfloor,\beta)/(\beta L^3)\to f(\beta)$ holds for every $\beta>0$, and at $\beta_c$ the strict inequality between finite one-sided derivatives is $f'_+(\beta_c)<f'_-(\beta_c)$ and the ordinary derivative does not exist.

He, Jauslin, Lebowitz and Peled (2026, abstract) proved a phase transition, in dimension $d>1$, for a continuum particle system whose pair potential contains a modified attractive Kac potential built on a partition of space into cubes, and wrote: "Previous results on phase transitions in continuum systems with stable potentials required the use of unphysical four-body interactions or special symmetries between the liquid and vapor." The statement here concerns one bounded continuous radial pair potential with an algebraic tail, at one density. A proof of the statement here has been claimed in an OpenAI preprint, "A radial continuum phase transition with algebraic decay" (24 September 2026).

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)
- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)
- [Multiscale bounded radial potential with a common free-energy corner](multiscale-bounded-radial-potential-with-a-common-free-energy-corner.md)

## Proof depends on

- [Multiscale bounded radial potential with a common free-energy corner](multiscale-bounded-radial-potential-with-a-common-free-energy-corner.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.RadialTransition.main` in the challenge file [lean/ComparatorChallenges/RadialTransition.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialTransition.lean#L57-L64), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialTransition.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/228.md)
- Q. He, I. Jauslin, J. Lebowitz and R. Peled, *Liquid–vapor transition in a model of a continuum particle system with finite-range modified Kac pair potential*, Communications in Mathematical Physics 407 (2026), no. 11, 240, <https://doi.org/10.1007/s00220-026-05735-w>: abstract; read in the arXiv version, <https://arxiv.org/abs/2510.24825v1>.
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026, released in the openai/math repository), Theorem 1.1 (whose interval of densities is centred at $5p/3$), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
