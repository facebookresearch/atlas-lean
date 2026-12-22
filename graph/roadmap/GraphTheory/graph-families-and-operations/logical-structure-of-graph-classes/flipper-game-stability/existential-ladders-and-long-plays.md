# Existential ladders give Localizer arbitrarily long plays

Let $\mathcal C$ be a class of simple undirected graphs, possibly infinite.
Fix one formula $\varphi(x,y)=\exists\bar z\,\alpha(x,y,\bar z)$ with a
quantifier-free matrix in the graph language expanded by unary predicates
and constants. The free variables $x,y$ are single vertices.

Suppose that for every positive integer $n$ some unary expansion of a member
of $\mathcal C$ has vertices $a_1,\ldots,a_n,b_1,\ldots,b_n$ such that

$$
\varphi(a_i,b_j)\quad\Longleftrightarrow\quad i<j
\qquad(1\le i,j\le n).
$$

There is a single positive radius $r$ such that for every positive integer
$\ell$ some nonempty $G\in\mathcal C$ admits a Localizer strategy preventing a
Flipper win for at least $\ell$ rounds in the radius-$r$ shrinking game with
atomic flips. The game is played on $G$, without the extra symbols.

## Depends on

- [The Flipper game at fixed radius](radius-flipper-game.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Recovering adjacency from a colored flip](../flip-breakability-dependence/recovering-adjacency.md)
- [Finite Ramsey theorem for pairs](../../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Expansion

Separate the locality bound and the extraction of a close ladder (Theorem 4.6
and Lemma 4.7) from the two moves. Give the finite versions of the flip
translation and the ball restriction of Lemmas 4.8 and 4.9. Track the number of
witnesses, the finite vocabulary and the ladder length required at each round.
The radius must not grow with the requested number of rounds.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §2.1, pp. 9–10, and §4.2, Lemma 4.5, p. 19, with Lemmas 4.7–4.9, pp. 20–22.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5, pp. 128:5–6, §2, pp. 128:7–8, and §3, the Localizer strategy for (6) to (2), p. 128:9.
