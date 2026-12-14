# Averaging and variation under the $p$-biased measure

Fix $0 < p < 1$, with the $p$-biased measures $\mu^n_p$ and $\mu^I_p$ and the norms of [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md). For $I \subseteq [n]$ and $f : \mathcal{P}([n]) \to \mathbb{R}$, the *averaging* of $f$ over $I$ is

$$\mathrm{Avg}_I[f](x) = \mathbb{E}_{z \sim \mu^I_p}\bigl[f((x \setminus I) \cup z)\bigr],$$

and the *variation* of $f$ on $I$ is $\mathrm{Vr}_f(I) = \|f - \mathrm{Avg}_I[f]\|_2^2$.

## Remarks

For sign-valued $f$, let two samples agree outside $I$ and independently resample their $I$-bits conditional on the common outside bits. Then $\mathrm{Vr}_f(I)$ is twice the probability of disagreement. In the Fourier sum the sets that contribute are those with $S\cap I\ne\varnothing$ (Kindler, Chapter 13, Definition 13.6).

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Chapter 13, the averaging projection and Definition 13.6.
