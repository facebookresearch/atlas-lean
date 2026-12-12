# Non-concentration of random walks on proper subgroups of $\mathrm{SL}_2(\mathbb{F}_p)$

For a symmetric finite set $S \subset \mathrm{SL}_2(\mathbb{Z})$ generating a Zariski-dense subgroup, the $k$-step random walk modulo $p$ at $k \asymp \log p$ assigns polynomially small mass $p^{-\kappa}$ to every proper subgroup of $\mathrm{SL}_2(\mathbb{F}_p)$.

Let $S \subset \mathrm{SL}_2(\mathbb{Z})$ be a finite symmetric subset generating a Zariski-dense (equivalently, non-elementary) subgroup $\Gamma = \langle S \rangle \le \mathrm{SL}_2(\mathbb{Z})$. For each prime $p$, let $\mu_p$ be the uniform probability measure on the reduction $S \bmod p$ in $\mathrm{SL}_2(\mathbb{F}_p)$.

Then there exist positive constants $c_1, \kappa > 0$ and a prime threshold $p_0$, depending only on $S$, such that for every prime $p \ge p_0$ and integer step $k = \lfloor c_1 \log p \rfloor$:

1. every proper subgroup $H < \mathrm{SL}_2(\mathbb{F}_p)$ and every $g \in \mathrm{SL}_2(\mathbb{F}_p)$ satisfy

$$\mu_p^{*k}(g H) \le p^{-\kappa};$$

2. the $\ell^2$-norm obeys $\|\mu_p^{*k}\|_2 \le p^{-\kappa}$.

The proof uses the classification of maximal subgroups of $\mathrm{SL}_2(\mathbb{F}_p)$ (Borel, dihedral, and bounded-order exceptional subgroups $A_4, S_4, A_5$), together with Kesten's spectral decay on a non-abelian free subgroup of $\Gamma$ and the fact that nontrivial words of length $c_1 \log p$ have matrix entries smaller than $p/2$ and hence cannot collapse modulo $p$.

*Formalization note.* In the Lean, $\mu_p$ is the pushforward of the uniform probability measure on $S$: the weight of $x$ is the number of $s \in S$ with $s \bmod p = x$, divided by $|S|$, so elements of $S$ with the same reduction add their weights. The Lean states only the non-concentration bound, not the proof route described above.

## Sources

- J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of $\mathrm{SL}_2(\mathbb{F}_p)$*, Ann. of Math. 167(2) (2008), 625–642, §3, Proposition 1, [DOI: 10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625).
