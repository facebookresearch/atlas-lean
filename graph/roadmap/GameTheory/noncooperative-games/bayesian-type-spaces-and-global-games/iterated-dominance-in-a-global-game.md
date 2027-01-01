# Iterated dominance in a global game

Let $G(\varepsilon)$ be a global game. For an observation $x_i$ of player $i$ and a strategy $s_j$ of the other player $j$, let $V_i(s_j\mid x_i)$ be player $i$'s conditional expected gain from choosing $a_i$ rather than $b_i$ after observing $x_i$ when $j$ uses $s_j$:

$$
V_i(s_j\mid x_i)=\mathbb{E}\Big[s_j(x_j)\big(g_i(a_i,a_j)-g_i(b_i,a_j)\big)+\big(1-s_j(x_j)\big)\big(g_i(a_i,b_j)-g_i(b_i,b_j)\big)\,\Big|\,x_i\Big],
$$

computed from the conditional distribution of $(g,x_j)$ given $x_i$ that the densities determine at every observation $x_i$ of positive density.

Set $A^0_i=B^0_i=\varnothing$ for $i=1,2$. For $n\ge 0$, let $S^n_i$ be the set of strategies $s_i$ with $s_i(x_i)=1$ for every $x_i\in A^n_i$ and $s_i(x_i)=0$ for every $x_i\in B^n_i$, and let

$$
A^{n+1}_i=\lbrace x_i : V_i(s_j\mid x_i)\gt 0\text{ for all } s_j\in S^n_j\rbrace,\qquad B^{n+1}_i=\lbrace x_i : V_i(s_j\mid x_i)\lt 0\text{ for all } s_j\in S^n_j\rbrace .
$$

A strategy of player $i$ survives iterated elimination of strictly dominated strategies if it lies in $S^n_i$ for every $n$. Let $A_i=\bigcup_{n\ge 0}A^n_i$ and $B_i=\bigcup_{n\ge 0}B^n_i$. The action profile $(a_1,a_2)$ is iteratively dominant at an observation $x$ if $x\in A_1\cap A_2$, and $(b_1,b_2)$ is iteratively dominant at $x$ if $x\in B_1\cap B_2$.

## Depends on

- [Global game](global-game.md)

## Sources

- Hans Carlsson and Eric van Damme, "Global Games and Equilibrium Selection", *Econometrica* 61(5):989–1018, 1993, [doi:10.2307/2951491](https://doi.org/10.2307/2951491), Section 3, p. 996.
