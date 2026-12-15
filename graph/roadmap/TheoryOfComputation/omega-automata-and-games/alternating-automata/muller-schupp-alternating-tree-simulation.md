# Muller–Schupp simulation theorem for alternating tree automata

Every alternating parity tree automaton can be simulated by a nondeterministic parity tree automaton with exponentially many states, which gives new proofs of the complementation results of Rabin, McNaughton and Safra.

**Theorem (Muller and Schupp, 1995).** Fix integers $k \ge 1$ (the branching) and a finite alphabet $\Sigma$; an input is a $k$-ary tree $t : \{1, \dots, k\}^{\ast} \to \Sigma$. An *alternating parity tree automaton* $\mathcal{A} = (Q, \Sigma, q_0, \delta, \Omega)$ has a finite set $Q$ of $n$ states, an initial state $q_0$, a priority function $\Omega : Q \to \{0, 1, \dots, d\}$, and a transition function assigning to each $q \in Q$ and $a \in \Sigma$ a positive Boolean formula $\delta(q, a)$ over atoms $(q', i) \in Q \times \{1, \dots, k\}$ (with $\mathrm{true}$ and $\mathrm{false}$ allowed). It accepts $t$ if Eve wins, from position $(\varepsilon, q_0)$, the *acceptance game*: at a position $(u, q)$ with $u$ a node of $t$, Eve chooses a set $M \subseteq Q \times \{1, \dots, k\}$ satisfying $\delta(q, t(u))$ (she loses if there is none), then Adam chooses $(q', i) \in M$ (he loses if $M = \emptyset$) and play moves to $(u i, q')$; Eve wins an infinite play if the largest priority $\Omega(q)$ of a state $q$ occurring infinitely often is even. Then there is a nondeterministic parity tree automaton $\mathcal{N}$ over $\Sigma$ and $k$-ary trees accepting exactly the trees accepted by $\mathcal{A}$, whose number of states is at most $2^{p(n)}$ and whose number of priorities is at most $p(n)$, for a polynomial $p$ independent of $\Sigma$, $k$ and the formulas $\delta(q, a)$; $\mathcal{N}$ is computable from $\mathcal{A}$.

## Expansion

We may assume $d \le 2n - 1$, since at most $n$ distinct priorities are used and renumbering them while preserving order and parity fits inside $\{0, 1, \dots, 2n - 1\}$ (leaving a gap of one integer whenever two consecutive used priorities have the same parity). The acceptance game is played on the infinite arena of positions over all nodes of the input tree, with finitely many priorities. After turning dead ends into sinks won by the player who is not stuck, positional determinacy of parity games on arbitrary arenas shows that if Eve wins from $(\varepsilon, q_0)$ she has a positional winning strategy on the positions reachable from $(\varepsilon, q_0)$. This induces at every node $u$ a pair $(R_u, s_u)$ consisting of the set $R_u \subseteq Q$ of *active* (reachable) states at $u$ and a partial *local strategy* $s_u$ mapping each $q \in R_u$ to a set $s_u(q) \subseteq Q \times \{1, \dots, k\}$ satisfying $\delta(q, t(u))$, where $R_\varepsilon = \{q_0\}$ and $R_{u i} = \{q' \in Q : \exists q \in R_u,\ (q', i) \in s_u(q)\}$ for each child direction $i$. In particular, unreachable states $q \notin R_u$ impose no constraint (even if $\delta(q, t(u)) = \mathrm{false}$), a reachable state $q \in R_u$ with $\delta(q, t(u)) = \mathrm{false}$ admits no valid $s_u(q)$ and rejects, and $s_u(q) = \emptyset$ (when $\delta(q, t(u))$ is satisfied by $\emptyset$, e.g. $\mathrm{true}$) wins immediately without spawning child obligations. Conversely, a valid labelling $u \mapsto (R_u, s_u)$ witnesses acceptance as soon as every infinite sequence of states $q_0 q_1 \cdots$ following it along some branch $i_1 i_2 \cdots$ (that is, $q_j \in R_{i_1 \cdots i_j}$ and $(q_{j+1}, i_{j+1}) \in s_{i_1 \cdots i_j}(q_j)$ for all $j$) satisfies the parity condition.

This branch condition is checked by a *branch monitor*: a nondeterministic parity word automaton with $O(n)$ states that, reading the pairs $(R_u, s_u)$ and directions along a branch, guesses a state sequence following the local strategies on active states and accepts if it violates the parity condition; it accepts exactly the branches carrying a bad infinite sequence. Converting it into a nondeterministic Büchi automaton with $O(n d) = O(n^2)$ states, determinizing (Safra; Piterman) and complementing gives a deterministic parity word automaton $\mathcal{D}$ with $2^{O(n^2 \log n)}$ states and $O(n^2)$ priorities accepting exactly the good branches. $\mathcal{N}$ stores the state of $\mathcal{D}$ together with the active state set $R_u \subseteq Q$ (multiplying the state count by at most $2^n$, still $2^{O(n^2 \log n)}$); at node $u$ it guesses $s_u$ on $R_u$, checks that $s_u(q)$ satisfies $\delta(q, t(u))$ for every $q \in R_u$, computes each child's active set $R_{u i}$, and sends $(R_{u i}, \delta_{\mathcal{D}}(p, (R_u, s_u, i)))$ to child $u i$. Its runs accept exactly when all branches are good, so $L(\mathcal{N}) = L(\mathcal{A})$ by the two directions above.

Key unstated prerequisites needed before this node is ready for formalization:

- Alternating parity tree automata, positive Boolean transition formulas and the acceptance game on the infinite input tree
- Positional determinacy of parity games on arbitrary (infinite) arenas with finitely many priorities
- Determinization of nondeterministic Büchi or parity word automata into deterministic parity automata (Safra; Piterman), with the stated state and priority bounds
- Composition of a deterministic word automaton running along all branches with a guessed labelling, to obtain a nondeterministic tree automaton

## Depends on

- [Acceptance of a tree as a game](../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)

## Proof depends on

- [Acceptance of a tree as a game](../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)
- [Parity games on arbitrary arenas are positionally determined](../muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)
- [Safra–Piterman determinization of Büchi automata: state bound](../parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)
- [Complementation of parity tree automata](../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)

## Sources

- D. E. Muller and P. E. Schupp, "Simulating alternating tree automata by nondeterministic automata: new results and new proofs of the theorems of Rabin, McNaughton and Safra", *Theoretical Computer Science* 141 (1995), 69–107, [https://doi.org/10.1016/0304-3975(94)00214-4](https://doi.org/10.1016/0304-3975(94)00214-4) (simulation theorem).
