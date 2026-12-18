# Static and dynamic martingale Benamou–Brenier problems

In the setting of the [martingale Benamou–Brenier problem](martingale-benamou-brenier-problem.md), with $\mu, \nu$ in convex order with finite second moments:

1. $WT(\mu, \nu) = MT(\mu, \nu) < \infty$;
2. the static problem has a unique optimizer $\pi^*$;
3. the dynamic problem has an optimizer $M^*$, unique in law;
4. $\pi^* = \mathrm{law}(M^*_0, M^*_1)$, and $M^*$ is obtained from $\pi^*$ by setting $M^*_t = E[\nabla F_X(B_1) \mid \mathcal F_t]$, where $X \sim \mu$ is independent of the Brownian motion $B$ with $B_0 = 0$ and $F_x$ is a convex function with $\nabla F_x$ pushing $\gamma^d$ forward to $\pi^*_x$.

## Depends on

- [The martingale Benamou–Brenier problem and stretched Brownian motion](martingale-benamou-brenier-problem.md)

## Proof depends on

- [Brenier's theorem](../../brenier-s-theorem/brenier.md)

## Proof route

Itô's formula gives $E[\int_0^1 \mathrm{tr}(\sigma_t)\,dt] = E[M_1 \cdot (B_1 - B_0)]$, and conditioning on $M_0$ turns this into the static objective for the kernel $\mathrm{law}(M_1 \mid M_0)$, so $WT \ge MT$. Conversely, for a feasible kernel the Brenier map $\nabla F_x$ from $\gamma^d$ to $\pi_x$ gives the martingale $E[\nabla F_x(B_1) \mid \mathcal F^B_t]$ started at $x$, whose objective is the inner supremum; so $WT \le MT$. Existence for the static problem uses weak compactness of martingale couplings, Cesàro convergence of kernels along a subsequence, concavity and upper semicontinuity of the inner supremum, and Fatou's lemma; uniqueness uses strict concavity of the inner supremum, a consequence of Brenier's theorem.

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>, read from arXiv:1708.04869v2, the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/>: Section 1.2, Theorem 1.5; Section 2, Theorem 2.2 and its proof.
