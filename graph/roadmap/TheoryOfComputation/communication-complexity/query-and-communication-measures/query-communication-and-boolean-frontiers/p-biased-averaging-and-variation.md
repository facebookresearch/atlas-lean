# Averaging and variation under the $p$-biased measure

Fix $0 < p < 1$, with the $p$-biased measures $\mu^n_p$ and $\mu^I_p$ and the norms of [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md). For $I \subseteq [n]$ and $f : \mathcal{P}([n]) \to \mathbb{R}$, the *averaging* of $f$ over $I$ is

$$\mathrm{Avg}_I[f](x) = \mathbb{E}_{z \sim \mu^I_p}\bigl[f((x \setminus I) \cup z)\bigr],$$

and the *variation* of $f$ on $I$ is $\mathrm{Vr}_f(I) = \|f - \mathrm{Avg}_I[f]\|_2^2$.

## Remarks

The source's claims beyond the statement above. Kindler writes: "One observes that $\mathrm{Avg}_I$ can also be written as the projection onto the set of Walsh-products whose support is disjoint from $I$, namely $\mathrm{Avg}_I[f] = \sum_{S \cap I = \emptyset} \widehat{f}(S) \chi_S$" and "The variation of $f$ on $I$ is twice the probability that $f$ yields different values, given two random inputs that agree on all the coordinates outside $I$" (Chapter 13), and Definition 13.6 reads "$\mathrm{Vr}_f(I) = \|f - \mathrm{Avg}_I[f]\|_2^2 = \sum_{S \cup I \ne \emptyset} \widehat{f}^2(S)$" [sic; the sum is over $S \cap I \ne \emptyset$].

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Chapter 13, the averaging projection and Definition 13.6.
