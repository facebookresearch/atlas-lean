# Configuration graph of a deterministic real-time pushdown automaton

Let $Q$ be a finite set of control states, $A$ a finite input alphabet, and $\Gamma$ a finite stack alphabet with bottom symbol $\bot$. A deterministic real-time pushdown automaton has an initial state $q_{\rm in}\in Q$, a set $F\subseteq Q$ of final states, and a partial function $\delta:Q\times\Gamma\times A\rightharpoonup Q\times\Gamma^{\le 2}$. Each transition reads one letter and replaces the top stack symbol by a word of length at most two. A replacement for $\bot$ is either $\bot$ or $\gamma\bot$ with $\gamma\ne\bot$; a replacement for any other symbol contains no $\bot$.

Its configuration graph $G_{\mathcal P}$ has **all** pairs $(q,\sigma)$ as vertices, where $q\in Q$ and $\sigma\in(\Gamma\setminus\{\bot\})^*\bot$. There is an $a$-edge from $(q,\gamma w)$ to $(q',uw)$ exactly when $\delta(q,\gamma,a)=(q',u)$. The initial configuration is $(q_{\rm in},\bot)$; the final configurations are precisely $(q,\bot)$ for $q\in F$. A *pushdown graph* is a labelled graph isomorphic to such a configuration graph.

## Depends on

- [Pushdown automaton](pushdown-automata/pda.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §2.1, p. 3 (automaton, configurations, transitions and isomorphism).
