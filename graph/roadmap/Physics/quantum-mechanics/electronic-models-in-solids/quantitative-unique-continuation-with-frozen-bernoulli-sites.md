# Quantitative unique continuation with frozen Bernoulli sites

**Theorem (Ding–Smart, Theorem 3.5).** Fix a target energy $\bar\lambda\in[0,9]$. Let the $V_x$, for $x\in\mathbb Z^2$, be independent, each equal to $0$ or $1$ with probability $1/2$. Set $(H\psi)(x)=(4+V_x)\psi(x)-\sum_{y:\,|x-y|=1}\psi(y)$, where the sum is over the four nearest neighbors of $x$.

For every sufficiently small $\varepsilon>0$ there is $\alpha>1$ with the following property. Let $Q=(a+[0,L)^2)\cap\mathbb Z^2$, where $a\in\mathbb Z^2$ and $L\ge\alpha$ is a power of two, and write $\tfrac12 Q$ for its concentric half-square. Suppose $F\subseteq Q$ is $\varepsilon$-regular in $Q$: every disjoint family of tilted squares in $Q$ that each violate the diagonal occupancy bound has total size at most $\varepsilon|Q|$. A tilted square is cut out by equal-length integer intervals for $x_1+x_2$ and $x_1-x_2$; it violates the bound when some diagonal of either orientation has more than an $\varepsilon$ fraction of its sites inside the square in $F$.

For every assignment $v:F\to\{0,1\}$, condition on $V_x=v(x)$ at all $x\in F$. With conditional probability at least $1-e^{-\varepsilon L^{1/4}}$, the following implication holds for all $\lambda\in[0,9]$ and all $\psi:\mathbb Z^2\to\mathbb R$: if $|\lambda-\bar\lambda|\le e^{-\alpha(L\log L)^{1/2}}$, $H\psi=\lambda\psi$ on $Q$, and $|\psi|\le 1$ on at least a $1-\varepsilon(L\log L)^{-1/2}$ fraction of the sites of $Q\setminus F$, then $|\psi|\le e^{\alpha L\log L}$ everywhere in $\tfrac12 Q$.

## Depends on

- [Regularity of frozen lattice sites](regularity-of-frozen-lattice-sites.md)

## Sources

- J. Ding and C. K. Smart, *Localization near the edge for the Anderson Bernoulli model on the two dimensional lattice*, arXiv:1809.09041v3 (2019), §1.1, p. 1 (operator and potential); §§2.1–2.3, p. 5 (energies and squares); §3.1, Definitions 3.1–3.4 and Theorem 3.5, p. 6. <https://arxiv.org/abs/1809.09041v3>
