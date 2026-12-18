# Variational eigenvalue bound with an auxiliary density

Use the epsilon graph comparison parameters. For fixed $1\le\ell\le n$ assume $\varepsilon\sqrt{\nu_\ell}+C(\theta+s)\le c_\ell$. Then, with probability at least $1-Cn\exp(-cn\theta^2s^m)$,

$$
|\nu_\ell^\varepsilon-\sigma\nu_\ell|\le C E_\ell\nu_\ell.
$$

The positive constants $C,c$ may vary between bounds and $c_\ell>0$ may depend on the index. They are independent of $n,\varepsilon,s,\theta$.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)

## Expansion

Prove the energy and norm comparisons for cell averages with respect to the auxiliary density and for interpolation by smoothing against $\mu$ at radius $\varepsilon-2s$. Apply the min–max formulas (2.6) and (2.14) with the factors of one half.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=8), Theorem 2.4(1), p. 8, and §4.1, (4.1)–(4.4), Propositions 4.1–4.2 and the trial spaces on pp. 22–23, 26–27.
