# The two-resource game of a guarded counter automaton

Given a guarded two-counter automaton $\Gamma$ and a target location $t$, form $G_{\Gamma,t}$ as a finite labeled arena with an edge relation, as in [careful cooperative rational synthesis](careful-cooperative-rational-synthesis-with-comm.md). The initial state is the initial location of $\Gamma$, and both common resources start at zero. Player 1 controls the automaton locations. There are three absorbing states $W_1,W_2,W'_2$, each with a zero-cost self-loop; their owner is immaterial. Player 1 and the global specification require a visit to $W_1$. Player 2 requires a visit to either $W_2$ or $W'_2$.

For each transition $\tau=(l,w,g,l')$, introduce two distinct Player 2 states $\tau_>$ and $\tau_<$. Write $a=(a_1,a_2)$ for the lower bounds and $b_1,b_2$ for the upper bounds. The path from $l$ through $\tau_>$ and $\tau_<$ to $l'$ has successive resource changes $(0,0)$, $-a$, and $a+w$.

- If $b_1$ is finite, there is also an edge from $\tau_>$ to $W_2$ of cost $(-(b_1+1),0)$.
- If $b_2$ is finite, there is also an edge from $\tau_>$ to $W'_2$ of cost $(0,-(b_2+1))$.

A missing upper bound contributes no challenge edge for that counter. At the target, a zero-cost edge from $t$ leads to a fresh Player 2 state $t_?$. From there the choices are $W_1$ at cost $(0,0)$, $W_2$ at cost $(-1,0)$, and $W'_2$ at cost $(0,-1)$. These gadgets and the sink loops give all the edges. The states themselves serve as atomic propositions, with each state labeled by its own name.

## Depends on

- [Zero-to-zero reachability in a guarded two-counter automaton](guarded-two-counter-reachability.md)
- [Careful cooperative rational synthesis with common resources](careful-cooperative-rational-synthesis-with-comm.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §2.1, pp. 5–6 (arena, edge relation and histories); §3.2, pp. 8–9, construction and Figures 2(a)–(d) and 3; pp. 9–10, initial location in the run used in the proof of Proposition 4.
