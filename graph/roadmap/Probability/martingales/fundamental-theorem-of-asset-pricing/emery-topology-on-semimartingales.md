# The Émery topology on semimartingales

Fix a finite horizon $[0,T]$. Let $\mathcal E$ be the bounded simple predictable scalar processes

$$K = \sum_{i=1}^n K_i\mathbf 1_{(\tau_{i-1},\tau_i]},$$

where the $\tau_i$ are increasing stopping times and $K_i$ is $\mathcal F_{\tau_{i-1}}$-measurable. For semimartingales $X$ and $Y$ starting at zero, the Émery distance is

$$d_{\rm E}(X,Y)=\sup_{K\in\mathcal E,\,\lVert K\rVert_\infty\le1}
E\!\left[1\wedge\sup_{0\le t\le T}|(K\mathbin\bullet(X-Y))_t|\right],$$

where $K\mathbin\bullet(X-Y)$ is the elementary stochastic integral. The topology induced by this distance is the *Émery topology*.

## Depends on

- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)

## Proof depends on

None.

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes, Chapter 1, §1: the definition immediately before Theorem 1.18.
