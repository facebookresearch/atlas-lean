# The Flipper game and monadic stability

A class of graphs is monadically stable exactly when, for each fixed radius, there is a round bound within which Flipper can force a single vertex to remain on every nonempty graph in the class. This includes hereditary classes; closure under induced subgraphs is not a hypothesis.

## Idea

Localizer chooses which ball survives; Flipper changes the distances that will determine the next ball. For example, if two vertices are more than $2r$ apart after a flip, no ball of radius $r$ can keep both. The forward direction turns this observation into a strategy. The converse turns a logical obstruction to stability into plays that outlast any proposed bound.

## Statements

- [The Flipper game characterization](characterization.md)
- [Atomic flips](atomic-flips.md)
- [The Flipper game at fixed radius](radius-flipper-game.md)
- [Flip-flat graph classes](flip-flatness.md)
- [Flip-flatness characterizes monadic stability](flip-flatness-and-stability.md)
- [A radius ball meets a scattered set at most once](ball-meets-scattered-set.md)
- [Predictable flip-flatness](predictable-flip-flatness.md)
- [The batched Flipper game](batched-flipper-game.md)
- [Batched Flipper wins give single-flip wins](batched-wins-give-single-flip-wins.md)
- [Monadically stable classes have bounded Flipper wins](stable-classes-have-bounded-flipper-wins.md)
- [Existential ladders give Localizer arbitrarily long plays](existential-ladders-and-long-plays.md)
- [Bounded Flipper wins force a stable edge relation](edge-stability-from-flipper-wins.md)
- [Monadic dependence for existential formulas on pairs](dependence-for-existential-pairs.md)
- [Bounded Flipper wins force dependence for existential pairs](existential-dependence-from-flipper-wins.md)
- [Pattern-free graph classes](pattern-free-classes.md)
- [Dependence for existential pairs excludes subdivision patterns](existential-dependence-excludes-patterns.md)
- [Separation by flips over marked vertices](separation-over-marked-vertices.md)
- [Separability in elementary graph extensions](separability-in-elementary-extensions.md)
- [Stable edges and excluded patterns give finite separators](separators-from-excluded-patterns.md)
- [The confining game with quantifier-free definable separation](confining-game-with-definable-separation.md)
- [Separability bounds the confining game](confining-wins-from-separability.md)
- [Bounded confining wins imply flip-flatness](flip-flatness-from-confining-wins.md)
- [Monadic stability from bounded wins in the shrinking game](monadic-stability-from-shrinking-wins.md)

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, LIPIcs 261, article 128, doi:10.4230/LIPIcs.ICALP.2023.128. Theorem 4 is the characterization; §2 gives the formal game and §§3–4 explain the proofs. Compare Theorem 3: in the Splitter game for nowhere dense classes, deleting a vertex takes the place of a flip.
