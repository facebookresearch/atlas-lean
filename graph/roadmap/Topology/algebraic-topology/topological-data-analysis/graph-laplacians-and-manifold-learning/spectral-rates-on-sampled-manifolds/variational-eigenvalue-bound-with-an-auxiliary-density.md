# Variational eigenvalue bound with an auxiliary density

Use the epsilon graph comparison parameters. For fixed $1\le\ell\le n$ assume $\varepsilon\sqrt{\nu_\ell}+C(\theta+s)\le c_\ell$. Then, with probability at least $1-Cn\exp(-cn\theta^2s^m)$,

$$
|\nu_\ell^\varepsilon-\sigma\nu_\ell|\le C E_\ell\nu_\ell.
$$

The positive constants $C,c$ may vary between bounds and $c_\ell>0$ may depend on the index. They are independent of $n,\varepsilon,s,\theta$.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

- [Min–max formulas for the graph and manifold energies](min-max-for-sampled-manifold-energies.md)
- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)

## Expansion

Use the min–max formulas at $h=\varepsilon$ with $L_\varepsilon=(\sigma/2)A_\varepsilon$ and $\Delta_p=A/2$. Compare the trial spaces in the two directions. Average on each transport cell with $\widetilde p\,dV$ (mass $1/n$), but smooth the piecewise constant extension at radius $\varepsilon-2s$ with $\mu=p\,dV$ in both the numerator and the normalizing integral. Establish the energy and norm comparisons before checking that the maps preserve the dimensions of the trial spaces.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=8), (2.4)–(2.6) and (2.13)–(2.14), pp. 5–7, Theorem 2.4(1), p. 8, and §4.1, (4.1)–(4.4), Propositions 4.1–4.2 and the trial spaces on pp. 22–23, 26–27.
