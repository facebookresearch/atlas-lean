# Deterministic visibly pushdown winning conditions reduce to finite-state ones

Let $\langle G, P \rangle$ be a [visibly pushdown modular game](visibly-pushdown-modular-game-problem.md) in which $P$ is a deterministic [visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md) with the Büchi or the co-Büchi condition, $d$ states and $g$ stack symbols, and let $k$ be the total number of exits of the modules of $G$. Then one can construct from $\langle G, P \rangle$, in polynomial time, an [ω-modular game](visibly-pushdown-modular-game-problem.md) $\langle G', A \rangle$ such that

1. $G'$ is a recursive game graph with $2k$ exits;
2. $A$ is a deterministic finite-state automaton with $O(dg)$ states and the same acceptance condition as $P$, Büchi or co-Büchi;
3. some modular strategy of player 0 wins $\langle G, P \rangle$ if and only if some modular strategy of player 0 wins $\langle G', A \rangle$.

## Remarks

The source's claims beyond the statement above. The reduction applies unchanged to reachability and to safety winning conditions (Section 4, p. 266).

## Depends on

- [Visibly pushdown modular games](visibly-pushdown-modular-game-problem.md)
- [Büchi and co-Büchi visibly pushdown automata](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md)
- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)

## Proof depends on

None.

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 1 (a polynomial-time reduction, p. 261) and Section 4 (the reduction with the modules of Figure 3, the sizes $2k$ and $O(dg)$, pp. 266–267).
