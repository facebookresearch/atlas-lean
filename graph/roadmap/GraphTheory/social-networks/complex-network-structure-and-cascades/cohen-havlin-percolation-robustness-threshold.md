# Percolation robustness threshold on configuration-model networks

For a supercritical configuration-model sequence with limiting degree distribution $(p_k)$ ($\langle k \rangle \in (0, \infty)$, $p_2 < 1$), uniform independent site and bond percolation share the critical retention threshold $\phi_c$ given by the ratio of $\langle k \rangle$ to $\langle k^2 \rangle - \langle k \rangle$ (and $0$ when $\langle k^2 \rangle = \infty$).

## Statement

Assume the Molloy–Reed regularity hypotheses ($p_k^{(n)} \to p_k$, $L_n / n \to \langle k \rangle \in (0, \infty)$, and $p_2 < 1$) and suppose the unpercolated network is supercritical, i.e., $Q = \sum_{k=0}^\infty k(k - 2) p_k > 0$ (equivalently $\langle k^2 \rangle > 2\langle k \rangle$, including $\langle k^2 \rangle = \infty$). Define the **critical retention threshold**

$$
\phi_c = \begin{cases} \dfrac{\langle k \rangle}{\langle k^2 \rangle - \langle k \rangle} & \text{if } \langle k^2 \rangle < \infty, \\[8pt] 0 & \text{if } \langle k^2 \rangle = \infty, \end{cases}
$$

so that $\phi_c \in [0, 1)$. Fix $\phi \in (0, 1)$, and let $G_n(\phi)$ denote either $G^{\mathrm{site}}_n(\phi)$ or $G^{\mathrm{bond}}_n(\phi)$.

1. (**Subcritical / fragmented regime.**) If $\phi < \phi_c$ (with $\langle k^2 \rangle < \infty$), then $|\mathcal{C}_1(G_n(\phi))| / n \xrightarrow{\mathbb{P}} 0$ as $n \to \infty$.
2. (**Supercritical / robust regime.**) If $\phi > \phi_c$, then there is a unique root $u \in [0, 1)$ of $u = 1 - \phi + \phi\, G_1(u)$, and as $n \to \infty$,

    $$
    \frac{|\mathcal{C}_1(G_n(\phi))|}{n} \xrightarrow{\mathbb{P}} S(\phi) > 0, \qquad \frac{|\mathcal{C}_2(G_n(\phi))|}{n} \xrightarrow{\mathbb{P}} 0,
    $$

    where $S_{\mathrm{site}}(\phi) = \phi\bigl(1 - G_0(u)\bigr)$ for site percolation and $S_{\mathrm{bond}}(\phi) = 1 - G_0(u)$ for bond percolation.

3. (**Heterogeneous degree-dependent site percolation.**) More generally, if each vertex of degree $k$ is independently retained with probability $\pi_k \in [0, 1]$, and there exists $j \ge 1$ with $p_j > 0$ and $\pi_j < 1$, then $G^{\mathrm{site}}_n(\pi)$ contains a giant component of linear order $\Theta(n)$ a.a.s. if $R(\pi) > 1$, and satisfies $|\mathcal{C}_1| / n \xrightarrow{\mathbb{P}} 0$ if $R(\pi) < 1$.

## Proof idea

By Janson's vertex-splitting reduction (replacing each deleted vertex or half-edge by degree-$1$ dummy vertices before pairing), both $G^{\mathrm{site}}_n(\phi)$ and $G^{\mathrm{bond}}_n(\phi)$ have exact distribution equivalent to a configuration model with thinned degree distribution whose mean excess degree equals $\phi\, G_1'(1^-) = \phi / \phi_c$ (when $\langle k^2 \rangle < \infty$, and $+ \infty$ otherwise). Applying the Molloy–Reed / Janson–Luczak giant-component criterion to the thinned configuration model shows that a giant component survives if and only if $\phi\, G_1'(1^-) > 1$, i.e., $\phi > \phi_c$, and identifies the surviving giant-component fraction $S(\phi)$ from the fixed point $u = 1 - \phi + \phi G_1(u)$.

## Depends on

- [Site and bond percolation on configuration-model networks](configuration-model-site-and-bond-percolation.md)
- [Molloy–Reed giant-component criterion](molloy-reed-giant-component-criterion.md)

## Proof depends on

- [Site and bond percolation on configuration-model networks](configuration-model-site-and-bond-percolation.md)
- [Molloy–Reed giant-component criterion](molloy-reed-giant-component-criterion.md)
- [Galton–Watson extinction criterion](../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Sources

- R. Cohen, K. Erez, D. ben-Avraham, and S. Havlin, ["Resilience of the Internet to random breakdowns"](https://doi.org/10.1103/PhysRevLett.85.4626), *Physical Review Letters* 85 (2000), no. 21, 4626–4628, Equations (3)–(5).
- D. S. Callaway, M. E. J. Newman, S. H. Strogatz, and D. J. Watts, ["Network robustness and fragility: Percolation on random graphs"](https://doi.org/10.1103/PhysRevLett.85.5468), *Physical Review Letters* 85 (2000), no. 25, 5468–5471.
- S. Janson, ["On percolation in random graphs with given vertex degrees"](https://doi.org/10.1214/EJP.v14-603), *Electronic Journal of Probability* 14 (2009), paper no. 5, 86–118, Theorem 3.9 and Remark 4.1 (uniform and degree-dependent site and bond percolation thresholds).
