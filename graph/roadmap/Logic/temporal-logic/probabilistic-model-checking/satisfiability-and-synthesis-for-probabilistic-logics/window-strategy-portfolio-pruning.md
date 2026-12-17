# Pruning a portfolio of window strategies

Let $M$ be a finite Markov decision process with a nonempty state set $S$, a nonempty finite action set $A$ available at every state, and rational transition probabilities $P(s,a,t)$. Fix an integer $L\ge 1$. A history of length $m\ge 0$ from $s$ is a sequence $(s_0,a_0,s_1,\ldots,a_{m-1},s_m)$ with $s_0=s$, $s_i\in S$, $a_i\in A$, and $P(s_i,a_i,s_{i+1})>0$ for $0\le i<m$. A horizon-$L$ window strategy at $s$ assigns a probability distribution on $A$ to each history from $s$ of length less than $L$. A portfolio $B$ assigns to each state $s$ a set $B_s$ of such window strategies at $s$; portfolios are ordered by componentwise inclusion.

The pruning operator $T$ retains $\delta\in B_s$ in $T(B)_s$ exactly when the following condition holds for every $a\in A$ and $t\in S$ with $P(s,a,t)>0$ and $\delta((s))(a)>0$. There is an $\eta\in B_t$ such that, for every history $\rho=(t_0,b_0,t_1,\ldots,b_{m-1},t_m)$ from $t$ of length $0\le m<L-1$ with positive probability under $\eta$, the distribution $\eta(\rho)$ equals the distribution assigned by $\delta$ to the history obtained by prepending $(s,a)$ to $\rho$. Here positive probability means that $\eta(\rho_{\le i})(b_i)P(t_i,b_i,t_{i+1})>0$ for each $0\le i<m$, where $\rho_{\le i}$ ends at $t_i$; the length-zero history has probability one. A transition whose action has probability zero under $\delta((s))$ imposes no continuation requirement.

## Depends on

- [Markov decision processes and adversaries](../markov-decision-processes-and-adversaries.md)

## Proof depends on

None.

## Sources

- B. Bordais, D. Busatto-Gaston, S. Guha and J.-F. Raskin, “Strategy Synthesis for Global Window PCTL,” ICALP 2022, doi:10.4230/LIPIcs.ICALP.2022.115, arXiv:2204.14107v1, Section 3, Definition 13 and the definition of the operator immediately preceding Lemma 19.
