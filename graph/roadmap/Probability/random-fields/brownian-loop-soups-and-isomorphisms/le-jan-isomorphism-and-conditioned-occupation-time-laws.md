# Le Jan's loop-soup isomorphism and conditional cable-graph cluster laws

The Laplace transform of a Markov loop soup's occupation field equals $\det(I + G\Lambda)^{-\alpha}$, yielding Le Jan's isomorphism $L(\mathcal{L}_{1/2}) \stackrel{d}{=} \frac{1}{2} h^2$, its cable-graph extension, and Lupu's exact conditional edge-connection probability $1 - \exp(-2c_{xy} h(x) h(y))$ given vertex values.

Let $G = (V, E, c)$ be a finite connected weighted graph with nonempty boundary $\partial V \subsetneq V$, interior $V_0 = V \setminus \partial V$, Green's function $G_{V_0} = (-\Delta_G|_{V_0})^{-1}$, and cable graph $\widetilde{G}$. Let $\mathcal{L}_\alpha$ be the Poisson point process of unrooted loops with intensity $\alpha\mu$, where $\mu = \sum_{x \in V_0} \int_0^\infty \frac{1}{t}\, p_t(x, x)\, \mathbb{P}^t_{x,x}\, dt$ (pushed forward to unrooted loops) is the loop measure of the killed chain of [Dynkin's isomorphism theorem on finite weighted graphs](dynkin-isomorphism-theorem-on-finite-graphs.md), with transition function $p_t$ and bridge laws $\mathbb{P}^t_{x,x}$, and let $L_x(\mathcal{L}_\alpha)$ be the total time its loops spend at $x$ (Le Jan 2010).

1. **Exact Laplace transform and Le Jan's isomorphism:** For every intensity parameter $\alpha > 0$ and every vector $\lambda \in [0, \infty)^{V_0}$, the discrete occupation-time field $L(\mathcal{L}_\alpha) = (L_x(\mathcal{L}_\alpha))_{x \in V_0}$ of the Markov loop soup on $V_0$ satisfies

$$
\mathbb{E}\!\left[\exp\bigl(-\langle \lambda, L(\mathcal{L}_\alpha) \rangle\bigr)\right] = \det\!\bigl(I_{V_0} + G_{V_0} \operatorname{diag}(\lambda)\bigr)^{-\alpha}.
$$

At $\alpha = 1/2$, this matches the Laplace transform $\det(I_{V_0} + G_{V_0}\operatorname{diag}(\lambda))^{-1/2}$ of $\frac{1}{2} h^2$ for the zero-boundary discrete GFF $h$, giving Le Jan's isomorphism $(L_x(\mathcal{L}_{1/2}))_{x \in V_0} \stackrel{d}{=} (\frac{1}{2} h(x)^2)_{x \in V_0}$; by Lupu's cable-graph extension (Proposition 2.1 of Lupu 2016), this extends to the full continuous field $(\tilde{L}_u(\widetilde{\mathcal{L}}_{1/2}))_{u \in \widetilde{G}} \stackrel{d}{=} (\frac{1}{2}\tilde{\varphi}(u)^2)_{u \in \widetilde{G}}$ on $\widetilde{G}$.

2. **Conditional edge-crossing and occupation-time law given vertex values:** Under Lupu's coupling at $\alpha = 1/2$, conditionally on the discrete vertex field $(h(x))_{x \in V} = (\tilde{\varphi}(x))_{x \in V}$ (and hence on the vertex occupation times $\tilde{L}_x = \frac{1}{2} h(x)^2$), the events $\{I_{\{x, y\}} \text{ is covered by a single loop-soup cluster}\}$ (equivalently $\{\tilde{\varphi}(u) \ne 0 \text{ for all } u \in I_{\{x, y\}}\}$) are conditionally independent across all edges $e = \{x, y\} \in E$, with exact conditional probability

$$
\mathbb{P}\!\left(x \leftrightarrow y \text{ inside } I_{\{x, y\}} \text{ in } \widetilde{\mathcal{L}}_{1/2} \;\middle|\; h\right) = \mathbf{1}_{\{h(x) h(y) > 0\}}\Bigl(1 - \exp\bigl(-2 c_{xy}\, h(x) h(y)\bigr)\Bigr).
$$

Moreover, conditionally on $(h(x))_{x \in V}$, the occupation-time processes $(\tilde{L}_u(\widetilde{\mathcal{L}}_{1/2}))_{u \in I_e}$ on distinct cables $I_e$ are conditionally independent, each distributed as half the square of the corresponding independent Brownian bridge connecting $h(x)$ and $h(y)$ on $[0, (2c_e)^{-1}]$.

## Depends on

- [Cable-graph Gaussian free field and cable-graph Brownian loop soup](cable-graph-gff-and-loop-soup.md)
- [Lupu's coupling of cable-graph loop-soup clusters with the Gaussian free field](lupu-cable-graph-loop-soup-gff-coupling.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Proof depends on

- [Cable-graph Gaussian free field and cable-graph Brownian loop soup](cable-graph-gff-and-loop-soup.md)
- [Lupu's coupling of cable-graph loop-soup clusters with the Gaussian free field](lupu-cable-graph-loop-soup-gff-coupling.md)
- [Green-function covariance of the discrete GFF](../gaussian-free-field/dgff-green-function-covariance.md)

## Sources

- Y. Le Jan, *Markov loops and renormalization*, Ann. Probab. 38 (2010), 1280–1319, [Project Euclid](https://doi.org/10.1214/09-AOP509), Section 3 and Proposition 6.
- Y. Le Jan, *Markov Paths, Loops and Fields*, École d'Été de Probabilités de Saint-Flour XXXVIII, Lecture Notes in Math. 2026, Springer (2011), [Springer](https://doi.org/10.1007/978-3-642-21216-1), Chapter 4.
- T. Lupu, *From loop clusters and random interlacements to the free field*, Ann. Probab. 44 (2016), 2117–2146, [Project Euclid](https://doi.org/10.1214/15-AOP1019), Proposition 2.1 and Section 2.
