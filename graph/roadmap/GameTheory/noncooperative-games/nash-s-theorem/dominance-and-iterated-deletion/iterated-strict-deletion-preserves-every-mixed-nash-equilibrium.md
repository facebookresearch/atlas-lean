# Iterated strict deletion preserves every mixed Nash equilibrium

Let $G$ be a finite game and $R^\infty$ its iterated strict-deletion limit. Every mixed Nash equilibrium of $G$ is supported in $R^\infty$, and a mixed profile supported in $R^\infty$ is a Nash equilibrium of $G$ if and only if it is a Nash equilibrium of the restriction of $G$ to $R^\infty$.

## Proof sketch

By induction on rounds: an equilibrium supported in $R^k$ is an equilibrium of the restricted game, so it gives zero weight to strategies dominated relative to $R^k$. A strategy deleted at some stage is dominated against all surviving opponent profiles, hence also against the equilibrium mixture, so restoring deleted strategies creates no profitable deviation.

## Depends on

- [Iterated deletion of strictly dominated strategies](iterated-deletion-of-strictly-dominated-strategies.md)
- [Mixed Nash equilibrium](../is-mixed-nash.md)

## Proof depends on

- [Mixed Nash equilibria put zero weight on strictly dominated strategies](mixed-nash-equilibria-put-zero-weight-on-strictly-dominated-strategies.md)

## Sources

- Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical Foundations*, electronic revision 1.1 (2010), Section 3.4.3, pp. 79–80, <https://www.masfoundations.org/download.html>: strict deletion, including domination by mixtures, preserves Nash equilibria.
- M. Yildiz, *Lecture Notes for 14.12 Economic Applications of Game Theory*, MIT OpenCourseWare (Fall 2012), [Chapter 5](https://old.ocw.mit.edu/courses/economics/14-12-economic-applications-of-game-theory-fall-2012/lecture-notes/MIT14_12F12_chapter5.pdf), Definition 5.1 (p. 67), and [Chapter 6](https://old.ocw.mit.edu/courses/economics/14-12-economic-applications-of-game-theory-fall-2012/lecture-notes/MIT14_12F12_chapter6.pdf), Theorem 6.2 (p. 86, pure equilibria), Exercise 6.1 (p. 89, asks for mixed support survival), and Section 6.5, solutions to Exercises 1 and 2 (p. 92, state mixed support survival and invariance).
