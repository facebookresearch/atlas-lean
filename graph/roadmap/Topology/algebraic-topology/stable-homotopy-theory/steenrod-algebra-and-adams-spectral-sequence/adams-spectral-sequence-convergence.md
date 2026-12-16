# Convergence and vanishing line of the Adams spectral sequence

For a finite spectrum $X$ and a bounded-below spectrum $Y$ of finite type, the mod-$p$ Adams spectral sequence converges strongly to $[X, Y^\wedge_p]_{t-s}$, where $Y^\wedge_p$ is the $p$-adic completion of $Y$. Moreover, at $p = 2$ the sphere $E_2$-page satisfies Adams's vanishing line above slope $1/2$ in positive stems.

Let $p$ be a prime, let $X$ be a finite spectrum, and let $Y$ be a bounded-below spectrum whose homotopy groups $\pi_k(Y)$ are finitely generated abelian groups in every degree $k \in \mathbb{Z}$ (so $[X, Y^\wedge_p]_n \cong [X, Y]_n \otimes_{\mathbb{Z}} \mathbb{Z}_p$ for every $n \in \mathbb{Z}$).

1. **Strong convergence:** let $F^s [X, Y^\wedge_p]_n = \operatorname{im}([X, Y_s^\wedge]_n \to [X, Y^\wedge_p]_n)$ denote the Adams filtration arising from an Adams resolution $Y_\bullet$. Then $\bigcap_{s \ge 0} F^s [X, Y^\wedge_p]_n = 0$, $\varprojlim_s ([X, Y^\wedge_p]_n / F^s) \cong [X, Y^\wedge_p]_n$, each bidegree $(s, t)$ admits only finitely many nonzero differentials, and

$$
E_\infty^{s,t}(X, Y) \cong F^s [X, Y^\wedge_p]_{t-s} \big/ F^{s+1} [X, Y^\wedge_p]_{t-s}.
$$

In particular, for $X = Y = \mathbb{S}$ and every $k \ge 1$ (where $\pi_k^s$ is finite by Serre's finiteness theorem), $(\pi_k^s)_p^\wedge$ is the $p$-Sylow subgroup of $\pi_k^s$, while for $k = 0$, $(\pi_0^s)_p^\wedge \cong \mathbb{Z}_p$.
2. **Adams vanishing line ($p = 2$):** for the mod-$2$ sphere Adams spectral sequence, define $U(s)$ for $s \ge 1$ by $U(4k) = 12k - 1$, $U(4k+1) = 12k + 2$, $U(4k+2) = 12k + 4$, and $U(4k+3) = 12k + 6$ (so in stem $t - s$, the threshold $U(s) - s$ takes the values $8k - 1, 8k + 1, 8k + 2, 8k + 3$). Then

$$
\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(\mathbb{F}_2, \mathbb{F}_2) = 0 \qquad \text{whenever } s < t < U(s).
$$

In particular, $\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(\mathbb{F}_2, \mathbb{F}_2) = 0$ whenever $0 < t - s < 2s - 3$ ($s \ge 1$).

## Expansion

Break the proof into: (1) identification of $\operatorname{holim}_s (Y / Y_s)$ with the Bousfield $H\mathbb{F}_p$-nilpotent completion $Y^\wedge_{H\mathbb{F}_p}$, which coincides with the $p$-adic completion $Y^\wedge_p$ for bounded-below finite-type spectra (Bousfield, *Topology* 1979, Theorem 6.6); (2) finite-dimensionality of $E_2^{s,t}$ in each bidegree $(s, t)$ ensuring Mittag–Leffler vanishing of $\lim^1$ in the Milnor exact sequence of the Adams tower; and (3) Adams's inductive vanishing-line theorem for $\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(M, \mathbb{F}_2)$ over the subalgebra $\mathcal{A}_2(0) = \Lambda(\operatorname{Sq}^1)$ and $\mathcal{A}_2(1) = \langle \operatorname{Sq}^1, \operatorname{Sq}^2 \rangle$.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and extensions](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)
- [Milnor exact sequence for a tower of spectra](../spectra-and-the-stable-homotopy-category/milnor-exact-sequence-of-a-tower.md)
- [Serre finiteness theorem for homotopy groups of spheres](../unstable-to-stable-and-serre-finiteness/serre-finiteness-theorem.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Milnor exact sequence for a tower of spectra](../spectra-and-the-stable-homotopy-category/milnor-exact-sequence-of-a-tower.md)
- [Convergence and extensions](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)
- [Serre finiteness theorem for homotopy groups of spheres](../unstable-to-stable-and-serre-finiteness/serre-finiteness-theorem.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Theorem 2.2.
- J. F. Adams, [“A periodicity theorem in homological algebra”](https://doi.org/10.1017/S0305004100039955), *Mathematical Proceedings of the Cambridge Philosophical Society* **62** (1966), 365–377, Theorem 2.1.
- A. K. Bousfield, [“The localization of spectra with respect to homology”](https://doi.org/10.1016/0040-9383(79)90018-1), *Topology* **18** (1979), 257–281, Theorem 6.6.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.2, and Chapter 3, Section 3.4.
