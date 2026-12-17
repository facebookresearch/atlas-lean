# Long-range order for the disordered XY model on the Nishimori line

Let $d \ge 3$. There are constants $\beta^* > 0$ and $a > 0$ with the following property. Let $\beta \ge \beta^*$, let $\Lambda \subset \mathbb Z^d$ be finite and let $x, y \in \Lambda$ be such that every $z \in \mathbb Z^d$ with $\|z - \tfrac{x+y}{2}\|_2 \le 2\|x - y\|_2$ lies in $\Lambda$. Then the [disordered XY model on the Nishimori line](disordered-xy-model-on-the-nishimori-line.md) on $\Lambda$ at inverse temperature $\beta$, with free boundary conditions and no magnetic field, satisfies

$$
\mathbb E^{XY}_\beta \big\langle \cos\big(\theta(x) - \theta(y)\big) \big\rangle_{\omega, \beta, \Lambda} \ \ge\ 1 - \sqrt{\frac{a \log \beta}{\beta}} .
$$

The constants $\beta^*$ and $a$ may depend on $d$ but not on $\beta$, $\Lambda$, $x$ or $y$.

## Depends on

- [The disordered XY model on the Nishimori line](disordered-xy-model-on-the-nishimori-line.md)

## Proof depends on


The source's proof (§2) combines its Lemma 2.1, by which, under the averaged quenched measure on the Nishimori line, the local energies $\theta(i) - \theta(j) + \omega_{i,j}$ of the edges have the joint law of the disorder variables $\omega_{i,j}$ themselves, with Theorem 2.4, a measure on paths in $\mathbb Z^3$ due to Benjamini, Pemantle and Peres with the property that two such paths rarely intersect, following the reconstruction argument of Abbe, Massoulié, Montanari, Sly and Srivastava.
- [Independence of the edge phases on the Nishimori line](nishimori-edge-phase-independence.md)
- [Exponential intersection tails for lattice paths](exponential-path-intersection-tails.md)
- [Diagonal path reconstruction identity on the Nishimori line](nishimori-path-reconstruction-identity.md)
- [Second-moment bound for diagonal Nishimori reconstruction](nishimori-reconstruction-second-moment.md)

## Remarks

The source's claims beyond the statement above. Theorem 1.3 also allows a random magnetic field: "Theorem 1.3. Let d ≥ 3. There exist constants $\beta^*, a > 0$ such that for all $\beta \ge \beta^*$, all magnetic fields $h = \{h_j\}$, all finite $\Lambda \subset \mathbb Z^d$ and all points $x, y \in \Lambda$ s.t. $B(\frac{x+y}{2}, 2\|x-y\|_2) \subset \Lambda$, $\mathbb E^{XY}_{\beta,h}\langle\cos(\theta(x)-\theta(y))\rangle_{\omega,\psi,\beta,h,\Lambda} \ge 1 - \sqrt{\frac{a\log\beta}{\beta}}$." (§1.2.3, p. 4), where "a random magnetic field $\sum_j h_j \cos(\theta(j) + \psi(j))$ is present" and "On the corresponding Nishimori line, the distribution of $\psi_j$ is $Z_h^{-1} e^{\sum_j h_j \cos(\psi(j))}$" (§1.2.2, p. 4). Remark 1: "By the correlation inequality of [MMSP78] (see Appendix) when $h = 0$, $\langle\cos(\theta(x)-\theta(y))\rangle_{\omega=0,\beta,\Lambda} \ge \langle\cos(\theta(x)-\theta(y))\rangle_{\omega,\beta,\Lambda}$ hence Theorem 1.3 implies long range order without disorder." (p. 4). Corollary 1.4, with $\langle\cdot\rangle^0$ the measure with $0$-Dirichlet boundary conditions: "the system acquires spontaneous magnetization for all $\beta \ge \beta^*$ in the following sense, let $\Lambda_n := \{-n, \ldots, n\}^d \subset \mathbb Z^d$, then $\liminf_{n\to\infty} \mathbb E^{XY}_\beta \langle\cos(\theta(0))\rangle^0_{\omega,\beta,\Lambda_n} \ge 1 - \sqrt{\frac{a\log\beta}{\beta}}$" (p. 5). Remark 14(2): "The current setup also extends to subdomains $\Lambda \subset \mathbb Z^d$ whose edges are equipped with inhomogeneous coupling constants $(J_{i,j})_{i\sim j}$ as far as an elliptic condition $J_{i,j} \ge J > 0$ is satisfied." (p. 19).

The source writes $B(\frac{x+y}{2}, 2\|x-y\|_2) \subset \Lambda$ without defining $B$; it uses the condition only to keep its cones of lattice paths inside $\Lambda$ (§2, Step 2 of the proof of Theorem 1.3, p. 12: "The (non-optimal) geometric condition $B(\frac{x+y}{2}, 2\|x-y\|_2) \subset \Lambda$ is there only to ensure that the above cones remain inside $\Lambda$."). The page reads it on the points of $\mathbb Z^d$ and assumes it for the closed ball. This assumption suffices for the source's condition whether its ball is open or closed.

## Expansion

The linked pages state the gauge identity of Lemma 2.1, the intersection-tail property in (2.5), and the diagonal reconstruction identity and second-moment estimate, conditional on suitable path laws. The remaining path input is the Benjamini–Pemantle–Peres existence theorem for infinite increasing paths in three dimensions (Theorem 2.4), the construction of finite diagonal path laws with uniform tails, and the directed-cone construction for general endpoints under the ball hypothesis, including parity adjustments and the extension to higher dimensions. The lower-bound argument also uses the single-edge asymptotic (2.7), applies the reconstruction estimates to the resulting path laws, and uses the mean-one normalization and Cauchy–Schwarz to obtain the stated two-point bound.

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022), 093302, <https://doi.org/10.1063/5.0087024>, read in [arXiv:2109.01617v3](https://arxiv.org/abs/2109.01617v3) (March 27, 2023): §1.2.2 and §1.2.3, Theorem 1.3 and Remark 1, p. 4; Corollary 1.4, p. 5; §2: Lemma 2.1, p. 7; Theorem 2.4, p. 10; Step 2 of the proof of Theorem 1.3, p. 12; Remark 14(2), p. 19.
