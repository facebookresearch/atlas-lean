# Nash's symmetric equilibrium theorem

Every finite symmetric game with a nonempty common action set has a symmetric mixed Nash equilibrium: there is a mixed strategy $x$ such that the profile in which every player plays $x$ is a mixed Nash equilibrium. In particular every symmetric bimatrix game has a symmetric Nash equilibrium.

## Proof sketch

Let every player but one play the same mixed strategy $x$. By symmetry the best-response set of the remaining player does not depend on which player it is, so $x \mapsto$ (best responses of one player against the others all playing $x$) is a correspondence on the single simplex of mixed strategies with nonempty convex values and closed graph. Kakutani's fixed-point theorem gives an $x$ lying in its own image; then $x$ is a best response to the others' $x$ for every player, so the profile in which every player plays $x$ is a Nash equilibrium.

## Depends on

- [Player-symmetric game and symmetric equilibrium](player-symmetric-game-and-symmetric-equilibrium.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Sources

- John Nash, "Non-Cooperative Games", Annals of Mathematics, 1951.
- John F. Nash, "Non-cooperative games", PhD thesis, Princeton University, 1950 (posted by Princeton University Library), §4, Theorem 4 (pp. 7–8).
- Christos H. Papadimitriou, "The Complexity of Finding Nash Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007.
