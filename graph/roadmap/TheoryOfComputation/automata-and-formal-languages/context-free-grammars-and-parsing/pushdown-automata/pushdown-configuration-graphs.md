# Configuration graphs of deterministic real-time pushdown automata

Let $Q$, $A$ and $\Gamma$ be finite sets of states, input letters and stack symbols, respectively.
Choose an initial state $q_{\mathrm{in}}\in Q$, a set $Q_F\subseteq Q$ of final states and a bottom symbol
$\bot\in\Gamma$. Write $D=\Gamma\setminus\{\bot\}$. For an alphabet $B$, let $B^*$ consist of all
finite words over $B$ and $B^{\le 2}$ of the words of length at most two. A deterministic real-time
[pushdown automaton](pda.md) $\mathcal P$ with these data has a partial transition function

$$
\delta:Q\times\Gamma\times A\rightharpoonup Q\times\Gamma^{\le 2}.
$$

Each [step](step.md) consumes one letter; there are no silent steps. If
$\delta(q,\gamma,a)=(q',u)$, the replacement word $u$ must be $\bot$ or $d\bot$ for some $d\in D$ when
$\gamma=\bot$. When $\gamma\in D$, the word $u$ belongs to $D^{\le 2}$, including the empty word.

The configuration graph $G_{\mathcal P}$ has **all** pairs $(q,\sigma)\in Q\times D^*\bot$ as vertices.
The stack top is on the left; there is no unread input in a vertex. Its directed edges are exactly

$$
(q,\gamma s)\xrightarrow{a}(q',us)\quad\text{for }\delta(q,\gamma,a)=(q',u),
$$

where $s$ is the stack suffix below $\gamma$. The initial vertex is $(q_{\mathrm{in}},\bot)$, and the
final vertices are precisely $(q,\bot)$ with $q\in Q_F$. A *pushdown graph* is a graph isomorphic to such
a configuration graph, respecting directions and edge labels.

## Depends on

- [Pushdown automaton](pda.md)
- [One step of a pushdown automaton](step.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), arXiv:1510.04000v2, §§2–2.1, p. 3 (through the definition of a pushdown graph).
