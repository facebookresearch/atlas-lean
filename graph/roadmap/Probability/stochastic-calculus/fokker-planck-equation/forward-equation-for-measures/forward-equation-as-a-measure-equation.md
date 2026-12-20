# The forward equation as an equation for measures

For a diffusion on $[0, 1]$ with drift $\mu$ and infinitesimal variance $\sigma^2$, the law $\mu_t$ of $X_t$ satisfies the forward equation in the weak sense: by the martingale property of $f(X_t) - \int_0^tLf(X_s)\,ds$, $\frac{d}{dt}\int f\,d\mu_t = \int Lf\,d\mu_t$ for every $f$ in a core of the generator. The density form $\partial_tp = -\partial_y(\mu p) + \frac12\partial_y^2(\sigma^2p)$ is derived by integrating the backward equation by parts against the transition density (Karlin and Taylor 1981, Chapter 15); the derivation discards boundary terms and requires $\mu$ to be differentiable and $\sigma^2$ to be twice differentiable. When the endpoints are absorbing those boundary terms carry mass: Zhao, Lascoux, Overall and Waxman (2013, Appendix A) use the complete distribution of the Wright–Fisher frequency, which integrates to $1$ over $[0, 1]$ and contains Dirac masses at $0$ and $1$ for loss and fixation, so that

$$\mu_t(dy) = P_x(X_t = 0)\,\delta_0(dy) + p(t, x, y)\,dy + P_x(X_t = 1)\,\delta_1(dy),$$

with an interior density of total mass $P_x(\tau > t)$, where $\tau$ is the absorption time. The forward equation is then an equation for $\mu_t$: the density form holds on $(0, 1)$, and, from the weak form with $f$ approximating the indicators of $\{0\}$ and $\{1\}$, the masses of the two atoms grow at the rates at which probability leaves the interior through each endpoint. Epstein and Pop (2019, Theorem 1.7 and Section 3) prove for generalized Kimura operators that the Dirichlet heat kernel solves the forward equation weakly in its final point.

## Depends on

- [Dynkin's formula at a fixed time](../../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/integral-generator.md)

## Proof depends on

- [One-dimensional distributions of a martingale-problem solution solve the forward equation](one-dimensional-distributions-solve-the-forward-equation.md)
- [Existence, uniqueness and endpoint atoms of the boundary-coupled weak solution](boundary-coupled-solution-endpoint-atoms.md)

## Expansion

No source read settles the statement as it stands, for a diffusion on $[0, 1]$ with drift $\mu$ and infinitesimal variance $\sigma^2$ under the regularity it names. The pages under `## Proof depends on` state, after Kurtz (1998), that the one-dimensional distributions $\nu_t$ of a solution of the $(A, \nu_0)$ martingale problem satisfy $\nu_t f = \nu_0 f + \int_0^t \nu_s Af \, ds$ for every $f$ in the domain of $A$, and, after Chalub and Souza (2009), that for infinitely differentiable coefficients $F$ and $G$ as on [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md) the forward equation $\partial_t p = \partial_x^2(Fp) - \partial_x(Gp)$ has exactly one boundary-coupled weak solution, up to equality for almost every $t$, from each positive initial measure $p^0$, which for almost every $t$ puts the masses $p^0(\{0\}) + \Psi(0) \int_0^t q(s, 0) \, ds$ and $p^0(\{1\}) + \Psi(1) \int_0^t q(s, 1) \, ds$ at the endpoints and has the density $q(t, \cdot)$ on $(0, 1)$. A good expansion relates these pages to the node's statement, from sources that prove the steps:

1. The differentiated form $\frac{d}{dt}\int f \, d\mu_t = \int Lf \, d\mu_t$ for every $f$ in a core of the generator; no source read states it.
2. The identification of $\mu_t$ with the boundary-coupled weak solution of its forward equation, started from the law of $X_0$, so that the masses at the endpoints are $P_x(X_t = 0)$ and $P_x(X_t = 1)$. Chalub and Souza identify the endpoint masses $a(t)$ and $b(t)$ with the probabilities of extinction and of fixation (Remark 1.3, p. 491) and give no proof. Leads: Epstein and Pop, Theorem 1.11, which expresses the transition probabilities of a generalized Kimura diffusion on a compact manifold with corners through the Dirichlet heat kernel of their Theorem 1.7 together with terms carried by the boundary components along which the operator is tangential, and their Lemma 3.12, which shows that the Dirichlet heat kernel solves the adjoint equation weakly in its forward variables.
3. The density form on $(0, 1)$, and the rates of change of the atoms as boundary fluxes, when $\mu$ is only differentiable and $\sigma^2$ only twice differentiable; [Probability current and boundary mass](../probability-current-and-boundary-mass.md) is the node for the current.
4. The neutral case without mutation, in which the interior density is Kimura's eigenfunction series and the atoms are the probabilities of loss and fixation by time $t$. Kimura (1955) obtains these series by a formal calculation from the moments ((5)–(8) and (12)–(17)). [Convergence and PDEs of the neutral Gegenbauer series](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-1955-eigen-series-convergence-and-pde-for.md) is the node for the convergence of the interior series and the equations it satisfies; it leaves the identification with the transition density of the killed diffusion to a separate claim.

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press, New York (1981), Chapter 15 (the forward equation).
- L. Zhao, M. Lascoux, A. D. J. Overall and D. Waxman, The characteristic trajectory of a fixing allele: a consequence of fictitious selection that arises from conditioning, Genetics 195 (2013), 993–1006, Appendix A. <https://doi.org/10.1534/genetics.113.156059>
- C. L. Epstein and C. A. Pop, Transition probabilities for degenerate diffusions arising in population genetics, Probab. Theory Related Fields 173 (2019), 537–603; Theorem 1.7, Theorem 1.11, Section 3 and Lemma 3.12 in the numbering of the arXiv version, arXiv:1608.02119v2. <https://doi.org/10.1007/s00440-018-0840-2>
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008), Chapter 7, Sections 7.3–7.7 (the diffusion facts cited above from Karlin and Taylor, Chapter 15). <https://doi.org/10.1007/978-0-387-78168-6>
- T. G. Kurtz, "Martingale problems for conditional distributions of Markov processes", *Electronic Journal of Probability* 3 (1998), paper no. 9, 1–29, Section 1, p. 2. <https://doi.org/10.1214/EJP.v3-31>
- F. A. C. C. Chalub and M. O. Souza, "A non-standard evolution problem arising in population genetics", *Communications in Mathematical Sciences* 7 (2009), no. 2, 489–502, Theorem 1.2 and Remark 1.3, p. 491, and Theorem 4.3, p. 496. <https://doi.org/10.4310/CMS.2009.v7.n2.a11>
- M. Kimura, "Solution of a process of random genetic drift with a continuous model", *Proceedings of the National Academy of Sciences of the USA* 41 (1955), 144–150, (5)–(8) and (12)–(17). <https://doi.org/10.1073/pnas.41.3.144>
