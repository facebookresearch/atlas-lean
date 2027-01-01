# Athreya's bootstrap failure for infinite-variance means

If the data have infinite variance and lie in the domain of attraction of a non-Gaussian stable law of index $1<\alpha<2$, the bootstrap distribution of the normalized sample mean has a random limit rather than the correct stable law, so the naive bootstrap is inconsistent.

**Theorem (Athreya).** Let $X_1, X_2, \dots$ be i.i.d. in the domain of attraction of a stable law with index $\alpha \in (1, 2)$: there are constants $a_n$ (regularly varying with index $1/\alpha$) such that $a_n^{-1}\sum_{i=1}^n (X_i - \mu) \rightsquigarrow S_\alpha$, a non-Gaussian stable law. Let $X_1^\ast, \dots, X_n^\ast$ be i.i.d. from the empirical distribution of $X_1, \dots, X_n$ and

$$
T_n^\ast = a_n^{-1}\sum_{i=1}^n (X_i^\ast - \bar X_n).
$$

Then the conditional distribution $\mathcal{L}^\ast(T_n^\ast)$ does not converge in probability to any fixed law; instead $\mathcal{L}^\ast(T_n^\ast)$ converges in distribution, as a random element of the space of probability measures with the weak topology, to a nondegenerate random infinitely divisible law determined by a Poisson point process. In particular the bootstrap is inconsistent for the distribution of the normalized mean.

## Expansion

The node needs: the point-process limit of the normalized signed observations $a_n^{-1}X_i$ away from zero, both tails included, which is a Poisson process on $\mathbb{R} \setminus \{0\}$ whose intensity is the Lévy measure of $S_\alpha$; the representation of $T_n^\ast$ given the data as a compound sum where the large observations are resampled an asymptotically Poisson(1) number of times each; conditional characteristic functions $\mathbb{E}^\ast e^{itT_n^\ast}$ expressed through the empirical measure of $a_n^{-1}X_i$; and the continuous mapping theorem showing these characteristic functions converge in law to a random characteristic function, which is not constant.

## Depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [The bootstrap of the maximum has an atom of mass $1 - e^{-1}$ at $0$](../../statistical-estimation/bootstrap-and-the-mallows-metric/tendsto-bootstrap-prob-max.md)

## Proof depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [The bootstrap of the maximum has an atom of mass $1 - e^{-1}$ at $0$](../../statistical-estimation/bootstrap-and-the-mallows-metric/tendsto-bootstrap-prob-max.md)

## Sources

- K. B. Athreya, "Bootstrap of the mean in the infinite variance case", *The Annals of Statistics*, 1987, Theorems 1 and 2, <https://doi.org/10.1214/aos/1176350371>.
