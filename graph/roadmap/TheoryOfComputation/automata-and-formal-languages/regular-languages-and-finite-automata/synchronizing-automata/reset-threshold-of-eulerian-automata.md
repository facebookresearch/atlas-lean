# Reset threshold of automata with balanced transitions

Let $\mathcal{A}$ be a total deterministic automaton with a set $Q$ of $n \ge 2$ states and a finite alphabet $\Sigma$
such that every state $q$ is the target of exactly $|\Sigma|$ transitions, that is,

$$
\#\{(p, a) \in Q \times \Sigma : p \cdot a = q\} = |\Sigma| .
$$

So the transition graph has at each vertex as many incoming as outgoing edges, as an Eulerian directed graph
does. If $\mathcal{A}$ is [synchronizing](synchronizing-automata-and-reset-words.md), then its
[reset threshold](reset-threshold.md) is at most

$$
(n-2)(n-1) + 1 = n^2 - 3n + 3 ,
$$

and in particular at most $(n-1)^2$.

## Expansion

A good expansion credits the known bound for automata on Eulerian directed graphs to a source with its exact
location. It adds a page for the extension step of the proof: under the hypotheses, for every set $S$ of
states with $0 < |S| < n$ there is a word $w$ of length at most $n - 1$ for which more than $|S|$ states are sent
into $S$ by $w$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Sources

- The result is derived here. M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for
  synchronizing automata", arXiv:2508.15655v4, January 2026, <https://arxiv.org/abs/2508.15655v4>, Section 2, lists
  classes of automata for which the conjecture is known (not read; unverified).
