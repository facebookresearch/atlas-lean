# Kesten's scaling relations for two-dimensional percolation

In two-dimensional percolation, near-critical quantities are governed by arm events at criticality at the correlation length, the first scale where the unfavoured crossing becomes unlikely.

**Theorem (Kesten's scaling relations).** Consider bond percolation on $\mathbb Z^2$ (or site percolation on the triangular lattice) with parameter $p$ near $p_c$, and write $\theta(p)=\Pr_p(0\leftrightarrow\infty)$ for $p>p_c$ and $\chi(p)=\mathbb E_p|C(0)|$ for $p<p_c$, where $C(0)$ is the open cluster of the origin. For bond percolation on $\mathbb Z^2$, let $\mathrm{LR}_n$ be the event of an open left-right crossing of the box $[0,n]^2$ by edges of $\mathbb Z^2$, and $\mathrm{TB}^*_n$ the event of a closed top-bottom crossing of the dual rectangle $[\tfrac12,n-\tfrac12]\times[-\tfrac12,n+\tfrac12]$ by dual edges, so that $\Pr_p(\mathrm{TB}^*_n)=1-\Pr_p(\mathrm{LR}_n)$. By the Russo–Seymour–Welsh theorem, $\delta_0=\inf_{n\ge1}\min\bigl(\Pr_{p_c}(\mathrm{LR}_n),\Pr_{p_c}(\mathrm{TB}^*_n)\bigr)>0$. Fix $\varepsilon_0\in(0,\delta_0)$ and define the characteristic length

$$L(p)=\min\{n\ge1:\Pr_p(\mathrm{LR}_n)\le\varepsilon_0\}\quad(p<p_c),\qquad L(p)=\min\{n\ge1:\Pr_p(\mathrm{TB}^*_n)\le\varepsilon_0\}\quad(p>p_c).$$

Since each crossing probability is continuous in $p$ and at least $\delta_0>\varepsilon_0$ at $p_c$, $L(p)\to\infty$ as $p\to p_c$. (For site percolation on the triangular lattice the same holds with crossings of rhombi, where by symmetry the critical crossing probability is $\tfrac12$ at every scale and any $\varepsilon_0\in(0,\tfrac12)$ may be used.)

Let $\pi_1(n)$ and $\pi_4(n)$ be the probabilities at $p_c$ of the one-arm event (an open path from the origin to distance $n$) and of the alternating open-closed-open-closed four-arm event from a neighbourhood of the origin to distance $n$. Then, with constants depending only on $\varepsilon_0$,

$$\theta(p)\asymp\pi_1(L(p))\ (p\downarrow p_c),\qquad \chi(p)\asymp L(p)^2\pi_1(L(p))^2\ (p\uparrow p_c),\qquad |p-p_c|\,L(p)^2\,\pi_4(L(p))\asymp1\ (p\to p_c).$$

Consequently, if $\pi_1(n)=n^{-\alpha_1+o(1)}$ and $\pi_4(n)=n^{-\alpha_4+o(1)}$, then $L(p)=|p-p_c|^{-\nu+o(1)}$ with $\nu=1/(2-\alpha_4)$, $\theta(p)=(p-p_c)^{\nu\alpha_1+o(1)}$ and $\chi(p)=|p-p_c|^{-\nu(2-2\alpha_1)+o(1)}$.

## Expansion

Use RSW estimates uniformly in p below the characteristic length to show that arm probabilities at p and at p_c are comparable on scales up to L(p). Combine with Russo's formula, which expresses the derivative of crossing probabilities as the expected number of pivotal edges, comparable to n^2 pi_4(n), to obtain the relation for L(p). Deduce the relations for theta and chi by comparing with the box of side L(p) and using exponential decay beyond that scale.

## Depends on

- [Russo–Seymour–Welsh theorem, two-sided form](../crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-two-sided.md)
- [Kesten's theorem](../phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)

## Proof depends on

- [Russo–Seymour–Welsh theorem, two-sided form](../crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-two-sided.md)
- [Russo's formula](../sharpness/russo-s-formula-for-percolation/russo-derivative.md)
- [Exponential decay below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/cross-prob-exp-decay-of-lt-pc.md)

## Sources

- H. Kesten, Scaling relations for 2D-percolation, Communications in Mathematical Physics 109 (1987), 109-156, <https://doi.org/10.1007/BF01205674>.
- P. Nolin, Near-critical percolation in two dimensions, Electronic Journal of Probability 13 (2008), 1562-1623, Section 3.1, <https://doi.org/10.1214/EJP.v13-565>.
