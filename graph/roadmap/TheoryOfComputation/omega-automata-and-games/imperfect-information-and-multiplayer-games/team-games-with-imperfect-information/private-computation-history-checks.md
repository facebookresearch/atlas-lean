# Checking computation histories with private requests

Demaine and Hearn reduce from acceptance of a Turing machine $M$ on the empty input. In the construction in the proof of their Theorem 7, each existential player supplies symbols of two computation histories of $M$. On every round the universal player privately selects one of the two histories for each player. A player therefore knows which of its own histories to advance, but not which history its teammate is advancing. The verifier compares symbols of histories that are aligned, or that are offset by one configuration, without storing an entire history.

The obligation for the [bounded-tape team computation game](bounded-tape-team-computation-game.md) is to specify an effective verifier construction and show that, with the game's stated terminal payoffs, the existential team can force a win exactly when $M$ accepts the empty input. Each player's strategy must use only that player's observations.

## Depends on

- [The bounded-tape team computation game](bounded-tape-team-computation-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The source problem is undecidable: no algorithm decides, given $M$, whether $M$ accepts the empty string. Erickson's Corollary 15(a) proves this exact fixed-input result by applying Rice's theorem to the property that the accepted language contains the empty string. Rejection and nontermination are both negative answers.

- [Rice's theorem for languages](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-language.md) (the partial-recursive-code formulation)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, pp. 149–162, §7.2, boxed *Team Computation Game* and proof of Theorem 7, including notes 8 and 9 ([authors' PDF](https://erikdemaine.org/papers/CL_Complexity2008/paper.pdf)).
- J. Erickson, [*Models of Computation*, Lecture 7: Undecidability](https://courses.engr.illinois.edu/cs374/sp2018/A/notes/models/07-undecidable.pdf), Fall 2016, Corollary 15(a), pp. 12–13 (acceptance on an empty initial tape).
