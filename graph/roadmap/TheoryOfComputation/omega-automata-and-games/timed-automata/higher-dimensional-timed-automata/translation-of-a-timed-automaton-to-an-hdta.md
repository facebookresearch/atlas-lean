# Translation of a timed automaton to an HDTA

Let $A=(\Sigma,C,Q,\bot,\top,I,E)$ be a timed automaton: $Q$ is its set of locations, $C$ its clocks, $I$ its location invariants, and $\bot,\top\subseteq Q$ its initial and accepting locations. The **higher-dimensional timed automaton** $H(A)$ keeps the alphabet $\Sigma$ and adds a fresh clock $c_T$ to $C$. Its cells are the disjoint union $Q\sqcup E$. The initial and accepting cells are precisely the original initial and accepting locations.

- A location $q$ is a cell with no events. Its invariant is $I(q)$ and its exit resets exactly $c_T$.
- An edge $e=(q,\varphi,a,R,q')$ is a cell with one event labeled $a$, with lower face $q$ and upper face $q'$. Its invariant is $\varphi\land c_T\leq 0$ and its exit resets exactly the clocks in $R$.

The clock $c_T$ is reset on leaving a location, so an edge cell admits no positive delay. In a location the original clocks advance under the original invariant.

## Depends on

- [Delay language of a timed automaton](delay-language-of-a-timed-automaton.md)
- [Higher-dimensional timed automata and their languages](higher-dimensional-timed-automata-and-their-lang.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §8, the construction preceding Example 52 (attributed there to U. Fahrenberg), and the proof of Lemma 54.
