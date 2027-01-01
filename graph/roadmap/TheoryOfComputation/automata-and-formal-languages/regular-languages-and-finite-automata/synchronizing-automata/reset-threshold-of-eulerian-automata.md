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

## Proof outline

Some letter sends two states to one state, since a composition of permutations of $n\ge2$ states is no reset word. Start with
the preimage of that state under such a letter: it has at least two elements. While the preimage is not all of $Q$, the extension
step below makes it larger with a word of length at most $n-1$. At most $n-2$ such steps give a reset word of length at most
$1+(n-2)(n-1)$.

## Expansion

A good expansion adds a page for the extension step of the proof: under the hypotheses, for every set $S$ of
states with $0 < |S| < n$ there is a word $w$ of length at most $n - 1$ for which more than $|S|$ states are sent
into $S$ by $w$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Sources

- J. Kari, [*Synchronizing finite automata on Eulerian digraphs*](https://doi.org/10.1016/S0304-3975(02)00405-X), *Theoretical
  Computer Science* 295(1–3), 2003, pp. 223–232, Lemma 4 and Theorem 3, as located in the survey of Volkov below, Section 2, item A6.
- M. Szykuła, [*Synchronizing Automata: Open Problems*](https://doi.org/10.4204/EPTCS.451.3), AFL 2026, EPTCS 451, pp. 33–47,
  pp. 42–43: an account of Kari's extension argument and the bound above.
- The result is derived here in the form above: a synchronizing automaton with balanced transitions has a connected transition
  graph, which is therefore Eulerian. M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for
  synchronizing automata", arXiv:2508.15655v4, January 2026, <https://arxiv.org/abs/2508.15655v4>, Section 2, lists
  classes of automata for which the conjecture is known (not read; unverified).
