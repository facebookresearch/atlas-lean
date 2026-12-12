# Monderer–Shapley cycle characterization of exact potential games

Let $G$ be a game with finitely many players and arbitrary strategy sets. The following are equivalent:

1. $G$ admits an exact potential;
2. $I(\gamma) = 0$ for every closed unilateral path $\gamma$;
3. $I(\gamma) = 0$ for every simple closed unilateral path;
4. $I(\gamma) = 0$ for every simple closed unilateral path of length $4$;
5. for all distinct players $i \ne j$, all profiles $s$ and all $a, a' \in S_i$, $b, b' \in S_j$, with $A = (a, b)$, $B = (a', b)$, $C = (a', b')$ and $D = (a, b')$, the other players' strategies fixed at $s$, the four signed cost differences sum to zero: $c_i(B) - c_i(A) + c_j(C) - c_j(B) + c_i(D) - c_i(C) + c_j(A) - c_j(D) = 0$.

## Proof sketch

An exact potential makes every path integral telescope. Conversely, fix a base profile and define $\Phi(s)$ as the integral of any unilateral path from the base to $s$; vanishing integrals on four-cycles allow any two such paths to be transformed into each other by local swaps, so $\Phi$ is well defined and is an exact potential.

## Expansion

Statement prerequisites:

- [Finite unilateral deviation path](../unilateral-path.md)
- [Path integral](../path-integral.md)
- [Closed unilateral path](../is-closed.md)
- [Simple closed unilateral path](../is-simple-closed.md)
- [Exact potential](../is-exact-potential.md)

## Sources

- Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior 14 (1996), 124–143, Section 2, Theorem 2.8 and Corollary 2.9, <https://doi.org/10.1006/game.1996.0044>.
