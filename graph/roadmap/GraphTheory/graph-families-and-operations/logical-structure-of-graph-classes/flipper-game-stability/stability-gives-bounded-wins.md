# Monadic stability gives bounded Flipper wins

If a class $\mathcal C$ of graphs is monadically stable, then for every radius $r\in\mathbb N$ there is a bound $k\in\mathbb N$ such that Flipper can win the radius-$r$ game on each nonempty graph $G\in\mathcal C$ within $k$ rounds, whatever Localizer plays.

The combinatorial proof uses *predictable* flip-flatness at radius $2r$. Fix an ordering of the vertices. From a sufficiently large set of centers previously chosen by Localizer, the proof extracts seven vertices that some bounded set of flips puts pairwise farther than $2r$ apart. The first five of the seven centers determine those flips. The strategy tests that prediction before the last two centers are chosen: one radius-$r$ ball cannot retain them both. Thus the list of centers cannot keep growing.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)
- [The Flipper game at fixed radius](radius-flipper-game.md)

## Proof depends on

- [Flip-flat graph classes](flip-flatness.md)
- [A radius ball meets a scattered set at most once](ball-meets-scattered-set.md)

## Expansion

State the five-vertex prediction theorem (Theorem 20) for a fixed vertex order. Use it to bound the number of stages in the strategy of §4, then simulate each bounded batch of flips by single-flip rounds as in §2. Ordinary flip-flatness alone does not tell Flipper which flips to try before the last two centers are played. An alternative route uses finite separators to bound the confining game at radius $2r$ (Corollary 15 and Theorem 16), then transfers the strategy to the shrinking game at radius $r$ (Lemma 10).

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, Theorems 4 and 6, pp. 128:4, 128:6; §2, “Batched flipping,” p. 128:8; §4, Theorem 20 and its application, pp. 128:14–16.
