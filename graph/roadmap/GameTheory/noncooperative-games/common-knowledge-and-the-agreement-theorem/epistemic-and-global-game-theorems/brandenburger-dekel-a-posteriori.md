# Brandenburger-Dekel: rationalizability equals a posteriori equilibrium

The action profiles of a finite game that are correlated rationalizable are exactly those played at some state of some a posteriori equilibrium, a subjective correlated equilibrium in which every player optimizes at every information cell.

**Setting.** A finite game $G=(I,(A_i),(g_i))$. Correlated rationalizability: $R_i^0=A_i$, and $a_i\in R_i^{k+1}$ iff $a_i\in R_i^k$ is a best reply to some $\mu\in\Delta(R_{-i}^k)$, with $R_{-i}^k=\prod_{j\ne i}R_j^k$; $R_i^\infty=\bigcap_kR_i^k$. An a posteriori equilibrium consists of a finite set $\Omega$, for each $i$ a partition $\mathcal{P}_i$ of $\Omega$, a subjective prior $p_i\in\Delta(\Omega)$ with $p_i(P)>0$ for every cell $P\in\mathcal{P}_i$, and $\mathcal{P}_i$-measurable maps $f_i:\Omega\to A_i$ such that for every $i$ and $\omega$

$$
f_i(\omega)\in\arg\max_{a_i\in A_i}\sum_{\omega'\in\Omega}p_i(\omega'\mid\mathcal{P}_i(\omega))\,g_i(a_i,f_{-i}(\omega')).
$$

**Theorem (Brandenburger-Dekel 1987).** An action profile $a\in A$ satisfies $a=f(\omega)$ for some a posteriori equilibrium and some state $\omega$ if and only if

$$
a\in\prod_{i\in I}R_i^\infty.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Brandenburger, A., and Dekel, E. (1987). Rationalizability and correlated equilibria. Econometrica 55, 1391-1402. [doi:10.2307/1913562](https://doi.org/10.2307/1913562)
