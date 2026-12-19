# Sequential rejection from a test martingale

**Lemma (Ramdas, Grünwald, Vovk and Shafer, Section 2.6, p. 581).** Let $P$ be a probability measure on a space with a discrete-time filtration. Let $(M_t)_{t\ge0}$ be a nonnegative martingale under $P$ for that filtration, with $M_0=1$. For $\alpha\in(0,1)$ and each integer $t\ge1$, set

$$\psi_t=\mathbf{1}\!\left\{\max_{0\le s\le t}M_s\ge1/\alpha\right\},$$

where the indicator is $1$ on the displayed event and $0$ otherwise. The decisions $\psi_t$ form a level-$\alpha$ sequential test of the null law $P$: they are nondecreasing in $t$ and satisfy

$$P(\exists t\ge1:\ \psi_t=1)\le\alpha.$$

The running maximum retains any earlier crossing, so once the test rejects it continues to record rejection. Ville's inequality bounds the probability of ever crossing the threshold.

## Depends on

- [Martingales, submartingales and supermartingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Ville's maximal inequality](ville/ville-maximal-ineq.md)

## Sources

- A. Ramdas, P. Grünwald, V. Vovk and G. Shafer, Game-theoretic statistics and safe anytime-valid inference, *Statistical Science* 38 (2023) 576–601, <https://doi.org/10.1214/23-STS894>: Section 2.2, p. 580, for the unit-start test martingale; Section 2.5, equation (8), p. 581, for the bound; Section 2.6, p. 581, for equation (11) and the threshold rule in the paragraph after the equivalent stopping-time definition that follows equation (11).
