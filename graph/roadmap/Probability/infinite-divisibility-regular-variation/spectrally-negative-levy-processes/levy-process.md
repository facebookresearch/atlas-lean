# Lévy process

Let $(\Omega,\mathcal F,\mathbb F,P)$ be a filtered probability space with a complete, right-continuous filtration $\mathbb F=(\mathcal F_t)_{t\ge0}$. A real-valued process $X=(X_t)_{t\ge0}$ is a Lévy process on this space if and only if it is adapted, every path is càdlàg, $P(X_0=0)=1$, and both of the following conditions hold. For every $0\le s\le t$, $X_t-X_s$ is independent of $\mathcal F_s$ and has the same law as $X_{t-s}$. For every everywhere-finite $\mathbb F$-stopping time $\tau$ and every $t\ge0$, $X_{\tau+t}-X_\tau$ is independent of $\mathcal F_\tau$ and has the same law as $X_t$.

## Remarks

The source's claims beyond the statement above. Kuznetsov, Kyprianou and Rivero, §1.1: “$X$ under $P_x$ has the same law as $x+X$ under $P$.” “The notation $E_x$ will be used for the obvious expectation operator.”

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1.1.
