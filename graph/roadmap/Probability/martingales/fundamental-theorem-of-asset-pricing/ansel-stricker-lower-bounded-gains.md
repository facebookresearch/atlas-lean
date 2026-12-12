# Lower-bounded gains from a local martingale (Ansel–Stricker)

Let $S$ be a càdlàg $\mathbb R^d$-valued local martingale on a finite time interval $[0,T]$ on a filtered probability space satisfying the usual conditions. Let $H$ be a predictable $S$-integrable process, and let $G=H\mathbin{\boldsymbol\cdot}S$ be its vector stochastic integral, with $G_0=0$. If there is a deterministic constant $a\ge 0$ such that, almost surely, $G_t\ge-a$ for every $t\in[0,T]$, then $G$ is a local martingale. Consequently $G$ is a supermartingale: $G+a$ is a nonnegative local martingale.

## Proof

For $n\ge1$, truncate the integrand by $H^n=H\mathbf 1_{\{\lVert H\rVert\le n\}}$. After a common localization, each $M^n=H^n\mathbin{\boldsymbol\cdot}S$ is a martingale, and $S$-integrability gives uniform convergence in probability of $M^n$ to $G$. At every stopping time $\tau$,

$$
\Delta M^n_\tau=\Delta G_\tau\,\mathbf 1_{\{\lVert H\rVert_\tau\le n\}},
$$

so both jump parts of $M^n$ are bounded by the corresponding jump parts of $G$. The deterministic lower bound supplies the local integrable lower bounds. The local-martingale limit criterion therefore shows that $G$ is a local martingale; its lower bound then gives the supermartingale conclusion.

## Depends on

- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)

## Proof depends on

- [Local-martingale limit under uniform convergence and controlled jumps](local-martingale-limit-under-uniform-convergence-and-controlled-jumps.md)

## Expansion

State and link predictable integrands, $S$-integrability for vector semimartingales, and the vector stochastic integral $H\mathbin{\boldsymbol\cdot}S$. For the proof, link that bounded predictable integrands of a local martingale give local martingales; that countably many local martingales admit the common localization used here; that the truncations $H^n\mathbin{\boldsymbol\cdot}S$ converge uniformly in probability to $H\mathbin{\boldsymbol\cdot}S$ for an $S$-integrable $H$; the jump identity $\Delta(H\mathbin{\boldsymbol\cdot}S)=H\,\Delta S$; and that a nonnegative local martingale is a supermartingale.

## Sources

- M. De Donno and M. Pratelli, [“On a lemma by Ansel and Stricker”](http://www.dm.unipi.it/~pratelli/research/AS-lemma.pdf), *Séminaire de Probabilités XL*, Lecture Notes in Mathematics 1899 (2007), 411–414, Corollary 2.
- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), Chapter 1, Lemma 4.7 and its use in the proof of Lemma 4.6.
