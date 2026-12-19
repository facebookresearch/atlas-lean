# Parity transduction games

Under the max-parity edge-labeled convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), an *$I$-parity graph* for a priority index $I$ is a triple $G = (V, E, L)$ where $V$ is a countable set of vertices, every vertex has at least one outgoing edge in $E \subseteq V \times V$, and $L : E \to I$ labels edges with priorities. An edge-labeled [parity game](../../parity-games/parity-game.md) $\mathcal{G} = (V_E \sqcup V_A, E, L)$ partitions $V$ into positions $V_E$ of Eve and $V_A$ of Adam, with Eve winning an infinite play $(e_l)_{l \in \mathbb{N}}$ when $\limsup_{l \to \infty} L(e_l)$ is even. In particular, for a complete edge-labeled nondeterministic $I$-parity tree automaton $\mathcal{A} = (\Sigma, Q, q_I, \Delta, \Omega)$ and a tree $t \in \mathrm{Tr}_\Sigma$, the [acceptance game](../../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md) $\mathcal{G}(\mathcal{A}, t)$ has Eve positions $\{0, 1\}^* \times Q$ and Adam positions $\{0, 1\}^* \times \Delta$, where from $(w, q)$ Eve moves to $(w, e)$ for some $e = (q, t(w), q_0, q_1) \in \Delta$ with edge priority $\min(I)$, and from $(w, e)$ Adam moves to $(w0, q_0)$ or $(w1, q_1)$ with the corresponding component of $\Omega(e) = (i_0, i_1)$.

Let $I$ be a priority index containing at least one even priority, let $J$ be an output priority index normalized so that $\min(J) \in \{1, 2\}$, and let $n \in \mathbb{N}$. For an $I$-parity graph $G = (V, E, L)$, the *$(J, n)$-priority transduction game* (or *parity transduction game*) $\mathcal{T}^n_J(G)$ is the two-player parity game between Eve and Adam whose configurations consist of:

- a current vertex $p \in V$;
- a *register* $r_j \in I$ for each even $2j \in J$, plus an additional register $r_0$ when $1 \in J$;
- a *counter* $c_{i, j} \in \{0, \dots, n\}$ for each odd $i \in I$ and each index $j$ such that $r_j$ is a register.

From an initial vertex $p_0 \in V$ with all counters initialized to $0$ and all registers initialized to the maximal even priority in $I$, step $l \in \mathbb{N}$ proceeds as follows:

1. Adam chooses an outgoing edge $e = (p, p') \in E$, and the vertex moves to $p'$.
2. Eve chooses a register $r_j$.
3. The step emits an output priority $w_l \in J$ (or terminates in an immediate loss for Eve):
   - if $j = 0$, then $w_l = 1$;
   - else if $r_j$ is even, then $w_l = 2j$;
   - else if $c_{r_j, j} = n$, then $w_l = 2j + 1$ and $c_{r_j, j} := 0$, except that if $2j + 1 \notin J$ Eve loses immediately;
   - otherwise, $w_l = 2j$ and $c_{r_j, j} := c_{r_j, j} + 1$.
4. If $L(e)$ is even, set $i := L(e)$; otherwise Eve chooses an odd priority $i \in I$ with $L(e) \le i$ (choice $\sharp$). Next, smaller counters are reset: $c_{i', j} := 0$ for every odd $i' \in I$ with $i' < i$, and whenever $r_j$ is odd, $c_{r_j, j'} := 0$ for every register index $j' < j$. After the counter resets, registers are updated by setting $r_j := i$ and $r_{j'} := \max(i, r_{j'})$ for every register index $j' > j$.

Eve wins an infinite play if $(w_l)_{l \in \mathbb{N}}$ is max-parity accepting; otherwise Adam wins.

For an $I$-parity game $\mathcal{G} = (V_E \sqcup V_A, E, L)$, the parity transduction game $\mathcal{T}^n_J(\mathcal{G})$ is defined in the same way except that in step 1 the player owning the current vertex $p$ chooses the outgoing edge $e = (p, p') \in E$ in $\mathcal{G}$ before Eve chooses her register.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Parity game](../../parity-games/parity-game.md)
- [Acceptance of a tree as a game](../../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)

## Proof depends on

None.

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 2.1, p. 160:5 ($I$-parity graphs and edge-labeled parity games), Section 2.3, p. 160:7 (acceptance game $\mathcal{G}(\mathcal{A}, t)$), and Section 3, pp. 160:9–160:10 (the parity transduction game $\mathcal{T}^n_J(G)$ and its extension $\mathcal{T}^n_J(\mathcal{G})$ to parity games).
