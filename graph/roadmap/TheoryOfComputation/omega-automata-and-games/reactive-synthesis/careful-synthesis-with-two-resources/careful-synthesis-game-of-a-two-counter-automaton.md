# The careful synthesis game of a two-counter automaton

Let $\Gamma = (L, \delta, l_0)$ be a [$2$-counter automaton](../../../equivalence-of-models/counter-machines/counter-automata-with-guards.md) and $t \in L$ a location such that every location other than $t$ is the source of some transition. The two-player arena $G_{\Gamma,t}$ with the cost function $c_{\Gamma,t}$ into $\mathbb Z^2$ and the objectives below is an instance of [careful cooperative rational synthesis](../careful-cooperative-rational-synthesis-with-comm.md) over two resources:

- **States.** The locations of $L$, two states $\tau_>$ and $\tau_<$ for each transition $\tau \in \delta$, and four further states $t_?$, $W_1$, $W_2$ and $W'_2$, all distinct. Player 2 owns the states $\tau_>$ and $\tau_<$ and the state $t_?$; Player 1 owns the locations and the states $W_1$, $W_2$ and $W'_2$. The initial state is $l_0$.
- **Edges of a transition.** For each transition $\tau = (l, (w_1, w_2), \vec g, l') \in \delta$, with lower bounds $d_1 = g_1[lo]$ and $d_3 = g_2[lo]$ and upper bounds $d_2 = g_1[up]$ and $d_4 = g_2[up]$, the edges $l \to \tau_>$ with cost $(0, 0)$, $\tau_> \to \tau_<$ with cost $(-d_1, -d_3)$ and $\tau_< \to l'$ with cost $(d_1 + w_1, d_3 + w_2)$; if $d_2 \ne \omega$, the edge $\tau_> \to W_2$ with cost $(-(d_2 + 1), 0)$; and if $d_4 \ne \omega$, the edge $\tau_> \to W'_2$ with cost $(0, -(d_4 + 1))$.
- **Edges of the target.** The edges $t \to t_?$ and $t_? \to W_1$ with cost $(0, 0)$, $t_? \to W_2$ with cost $(-1, 0)$ and $t_? \to W'_2$ with cost $(0, -1)$.
- **Sinks.** The loops $W_1 \to W_1$, $W_2 \to W_2$ and $W'_2 \to W'_2$ with cost $(0, 0)$.

There are no other states or edges. The atomic propositions are the states, and each state is labelled by itself. Player 1's objective is $\Diamond W_1$, to reach $W_1$; Player 2's objective is $\Diamond W_2 \vee \Diamond W'_2$, to reach $W_2$ or $W'_2$; and the global specification is Player 1's objective $\Diamond W_1$.

The source does not say who owns $W_1$, $W_2$ and $W'_2$, each of which has a single successor, and it names the initial state $s_{\Gamma,t}$ without defining it; the page gives these states to Player 1 and starts at $l_0$, the first state of the plays in the source's proof. The source's construction does not treat locations other than $t$ without an outgoing transition; the page excludes them.

## Depends on

- [Counter automata with guards and their reachability problem](../../../equivalence-of-models/counter-machines/counter-automata-with-guards.md)
- [Careful cooperative rational synthesis with common resources](../careful-cooperative-rational-synthesis-with-comm.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)
- [Disjunction in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/or.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read as arXiv:2207.09707v1, the proceedings' typeset version with its page numbers: Section 3.2, the construction of the game with Figures 2 and 3 (pp. 8–9).
