# BPP relative to the Kolmogorov-random strings equals P relative to them

Let $R_K = \{x : K(x) \ge |x|/2\}$ be the set of strings of high [Kolmogorov complexity](../../../kolmogorov-complexity/k.md).

**Theorem.** $\mathrm{BPP}^{R_K} = \mathrm{P}^{R_K}$.

## Depends on

- [Kolmogorov complexity](../../../kolmogorov-complexity/k.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)

## Proof depends on

- [Symmetry of information: a lower bound on the Kolmogorov complexity of a concatenation](symmetry-of-information-lower-bound.md)
- [Relativized Impagliazzo–Wigderson generator from a hard function on logarithmically many bits](relativized-impagliazzo-wigderson-generator.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.2, Lemma 23 and its proof, which builds with the oracle $R_K$, block by block, a string of length polynomial in $n$ in $R_K$ using the symmetry-of-information claim, and uses it as the hard function for the generator of Theorem 19.
