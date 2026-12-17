# Absolute-time satisfaction for CSL

Let $S$ be a nonempty finite state set and let $L(s)\subseteq\mathrm{AP}$ be the label of each $s\in S$. Let $\Omega$ be a nonempty set of paths $\omega:[0,\infty)\to S$, equipped with a sigma-algebra $\mathcal F$ and a probability measure $\mu$ on $\mathcal F$. At a state $s$, an atom $a$ holds exactly when $a\in L(s)$; negation reverses truth and conjunction requires both conjuncts to hold. A path $\omega$ satisfies $\varphi=\Phi_0\,\mathrm{U}^{I_0}\,\Phi_1\cdots\mathrm{U}^{I_{K-1}}\,\Phi_K$ exactly when there are real times $t_0<\cdots<t_{K-1}$ with $t_k\in I_k$ for every $0\le k<K$, such that, with $t_{-1}=0$, $\Phi_k$ holds at $\omega(u)$ for every $u\in[t_{k-1},t_k)$ and every $0\le k<K$, and $\Phi_K$ holds at $\omega(t_{K-1})$. Each $t_k$ is measured from the start of the path, not from the preceding switch. When $E_\varphi=\{\omega\in\Omega:\omega\text{ satisfies }\varphi\}$ belongs to $\mathcal F$, the model formula $\Pr_{\sim c}(\varphi)$ holds under $\mu$ exactly when $\mu(E_\varphi)\sim c$.

## Depends on

- [Syntax of CSL with disjoint time windows](csl-absolute-time-syntax.md)

## Proof depends on

None.

## Sources

- M. Xu, J. Mei, J. Guan, Y. Deng, and N. Yu, "Checking continuous stochastic logic against quantum continuous-time Markov chains", Logical Methods in Computer Science 21(4) (2025), doi:10.46298/LMCS-21(4:22)2025, Definition 4.2, p. 22:16.
