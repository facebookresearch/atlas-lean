# The bounded-tape team computation game

An instance consists of a finite set $O$ of moves, a Turing machine $S$ with a tape of fixed length $k$, and a tape alphabet containing $O$ and the two request symbols $A,B$. The tape starts empty. A universal player and two existential players take turns in the order $\forall,\exists_1,\exists_2$, starting with $\forall$.

On each turn after the first, $\forall$ first records the two existential players' last moves in reserved tape cells. On every turn, including the first, $\forall$ runs $S$ until it terminates or has taken $k$ steps. In Demaine and Hearn's game rules, acceptance wins for $\forall$ and rejection wins for the existential team. If neither occurs, the tape contents persist. The universal player chooses a pair $(x,y)\in\{A,B\}^2$ and writes it in reserved cells. Player $\exists_1$ sees only $x$ and chooses a move from $O$; player $\exists_2$ sees only $y$ and chooses a move from $O$. Neither sees the tape or the other's moves.

The question is whether the two existential players have strategies, each using only its player's own observation history, that guarantee a win against every play by $\forall$. A play that continues indefinitely is not a win for them.

## Depends on

This node has no prerequisites.

## Proof depends on

None.

## Sources

- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, pp. 149–162, §7.2, boxed *Team Computation Game* immediately before Theorem 7 ([authors' PDF](https://erikdemaine.org/papers/CL_Complexity2008/paper.pdf)).
