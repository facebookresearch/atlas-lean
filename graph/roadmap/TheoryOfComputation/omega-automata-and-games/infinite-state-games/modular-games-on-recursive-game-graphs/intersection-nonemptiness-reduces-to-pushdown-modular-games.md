# Intersection nonemptiness of pushdown languages reduces to pushdown modular games

Let $P_1$ and $P_2$ be [pushdown automata](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md) of the kind used in [pushdown modular games](modular-games-on-recursive-game-graphs.md), with finite sets of states and stack symbols and a set of final states, over a finite alphabet $\Sigma = \{\sigma_1, \dots, \sigma_n\}$, and let $L_1, L_2 \subseteq \Sigma^*$ be the sets of finite words they accept by final state, a word being accepted when some run on it ends in a final state. Let $a_1$, $a_2$ and $\sharp$ be three letters not in $\Sigma$. Build the following pushdown modular game $\langle G, P \rangle$ over the alphabet $\Sigma \cup \{a_1, a_2, \sharp\}$, where each vertex is labelled by one letter.

- The recursive game graph $G$ has a main module $m_{in}$ and one module $m$. In $m_{in}$, the entry $e_{in}$, labelled $\sharp$, belongs to player 1 and has one move to each of two nodes $u_1$ and $u_2$, labelled $a_1$ and $a_2$; from each $u_i$ the only move is to the call $(b, e_m)$ of a box $b$ that calls $m$, and this call is labelled $\sharp$. In $m$, every vertex belongs to player 0: the entry $e_m$, labelled $\sharp$, has one move to each of the nodes $v_1, \dots, v_n$, with $v_j$ labelled $\sigma_j$, and to a node $s$, labelled $\sharp$; each $v_j$ has one move to each $v_k$ and to $s$; and $s$ has no moves.
- The pushdown automaton $P$ has the states and stack symbols of $P_1$ and $P_2$, renamed apart, and a fresh stack symbol $\bot$, its initial stack symbol. It reads $\sharp$, then $a_i$ for some $i \in \{1, 2\}$, then a letter $\sharp$, and then a second letter $\sharp$, on which it pushes the initial stack symbol of $P_i$ above $\bot$ and enters the initial state of $P_i$; from then on it behaves as $P_i$, which has no moves with $\bot$ on top. In addition, each final state of $P_i$ gets a move on $\sharp$ to $q_f$, the only final state of $P$, for every top stack symbol, $\bot$ included. If $P_1$ and $P_2$ are deterministic and have no $\varepsilon$-moves, as the real-time automata of [the intersection emptiness theorem for one-turn automata](intersection-emptiness-of-real-time-one-turn-dpda-languages-is-undecidable.md) are, then $P$ is deterministic and has no $\varepsilon$-moves. The construction is effective.

In this game plays may be finite: a play that reaches $s$ ends there, no move being required at $s$, and its word is the finite word $\sharp a_i \sharp \sharp w \sharp$ of the labels along it, where $a_i$ labels the node visited in $m_{in}$ and $w \in \Sigma^*$ is the word of the nodes $v_j$ visited. A modular strategy of player 0 is winning when every play that conforms to it ends at $s$ with a word that $P$ accepts by final state.

Then some modular strategy of player 0 is winning in $\langle G, P \rangle$ if and only if $L_1 \cap L_2 \neq \emptyset$.

## Expansion

The modified construction, with the fresh bottom symbol and the $\varepsilon$-free determinism claim, is derived here; its proof is in the description of the change that added this page. A good expansion adds pages for the composed automaton $P$, its determinism and absence of $\varepsilon$-moves, and the two directions of the equivalence.

## Remarks

The source's claims beyond the statement above. The source allows finite plays (§2, p. 263) and leaves the acceptance condition of $P$ implicit; it asserts that $P$ is deterministic when $P_1$ and $P_2$ are, without the proviso on $\varepsilon$-moves (§3, pp. 264–265).

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, which supplies the base construction (§3, pp. 264–265); the modified construction, with the fresh bottom symbol $\bot$, the equivalence for it and the $\varepsilon$-free determinism claim are derived here. Read: plays, possibly finite, and winning strategies (§2, pp. 263–264); pushdown modular games and deterministic pushdown automata (§3, p. 264); the reduction before Theorem 1, with Figure 2 (§3, pp. 264–265). <https://arxiv.org/abs/1408.5969v1>
