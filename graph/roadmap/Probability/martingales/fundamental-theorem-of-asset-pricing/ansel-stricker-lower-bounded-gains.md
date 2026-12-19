# Lower-bounded gains from a local martingale (Ansel–Stricker)

Let $S$ be a càdlàg $\mathbb R^d$-valued local martingale on a finite time interval $[0,T]$ on a filtered probability space satisfying the usual conditions. Let $H$ be a predictable $S$-integrable process, and let $G=H\cdot S$ be its vector stochastic integral, with $G_0=0$. If there is a deterministic constant $a\ge 0$ such that, almost surely, $G_t\ge-a$ for every $t\in[0,T]$, then $G$ is a local martingale on $[0,T]$ in the sense of the local-martingale limit criterion. Extending the filtration after $T$ by $\mathcal F_t=\mathcal F_T$ and extending $G+a$ by $(G+a)_t=G_{t\wedge T}+a$ makes it a nonnegative local martingale in the sense of the linked localization page; consequently $G$ is a supermartingale on $[0,T]$.

## Proof

For $n\ge1$, truncate the integrand by $H^n=H\mathbf 1_{\{\lVert H\rVert\le n\}}$. After a common localization, each $M^n=H^n\cdot S$ is a martingale, and $S$-integrability gives uniform convergence in probability of $M^n$ to $G$. At every stopping time $\tau$,

$$
\Delta M^n_\tau=\Delta G_\tau\,\mathbf 1_{\{\lVert H_\tau\rVert\le n\}},
$$

so both jump parts of $M^n$ are bounded by the corresponding jump parts of $G$. The deterministic lower bound supplies the local integrable lower bounds. The local-martingale limit criterion therefore shows that $G$ is a local martingale on $[0,T]$. Holding the filtration fixed at $\mathcal F_T$ after $T$ and extending $G+a$ by $G_{t\wedge T}+a$ gives a nonnegative local martingale on $[0,\infty)$ in the sense of the linked localization page, hence a supermartingale; restricting back to $[0,T]$ gives the conclusion.

## Depends on

- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)

## Proof depends on

- [Local-martingale limit under uniform convergence and controlled jumps](local-martingale-limit-under-uniform-convergence-and-controlled-jumps.md)

## Expansion

State and link predictable integrands, $S$-integrability for vector semimartingales, and the vector stochastic integral $H\cdot S$. For the proof, link that bounded predictable integrands of a local martingale give local martingales; that countably many local martingales admit the common localization used here; that the truncations $H^n\cdot S$ converge uniformly in probability to $H\cdot S$ for an $S$-integrable $H$; and the jump identity $\Delta(H\cdot S)=H\,\Delta S$.

## Sources

- M. De Donno and M. Pratelli, [“On a lemma by Ansel and Stricker”](http://www.dm.unipi.it/~pratelli/research/AS-lemma.pdf), *Séminaire de Probabilités XL*, Lecture Notes in Mathematics 1899 (2007), 411–414, Corollary 2.
- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes, version of 8 January 2018, Chapter 1, Section 4 (“Arbitrage and Martingale Measures”), Lemma 4.7 and its use in the proof of Lemma 4.6, pp. 27–28.
