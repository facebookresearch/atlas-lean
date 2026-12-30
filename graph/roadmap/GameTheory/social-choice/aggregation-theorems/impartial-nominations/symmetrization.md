# Symmetrization of a randomized nomination rule

Let $N$ be a finite set of $n$ agents with decidable equality. The *symmetrization* of a [randomized nomination rule](randomized-rule.md) $\varphi$ is the randomized nomination rule $\varphi^{\mathrm{sym}}$ that averages $\varphi$ over all [renamings](profile-renaming.md) of the agents. For every profile $x \in N^N_-$ and every $i \in N$,

$$\varphi^{\mathrm{sym}}_i(x) = \frac{1}{n!} \sum_{\sigma} \varphi_{\sigma(i)}(x^\sigma),$$

the sum running over all permutations $\sigma$ of $N$.

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>. Section 4, p. 189: the symmetrization.
