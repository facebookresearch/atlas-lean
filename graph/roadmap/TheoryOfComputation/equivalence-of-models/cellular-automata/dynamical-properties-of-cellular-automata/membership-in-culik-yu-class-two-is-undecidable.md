# Membership in Culik–Yu Class Two and Class One within Class Two are undecidable

For one-dimensional cellular automata it is undecidable whether a given automaton is in Class Two, and undecidable whether a given automaton of Class Two is in Class One.

The classes are the [Culik–Yu classes](culik-yu-classes-of-cellular-automata.md); a cellular automaton is given by its finite state set, finite neighborhood, local rule table and distinguished quiescent state.

**Theorem (Culik and Yu).**

1. (Theorem 8) It is undecidable whether a given cellular automaton is in Class Two.
2. (Theorem 9) It is undecidable whether a given cellular automaton of Class Two is in Class One.

In the proof of Theorem 8 the source assigns to each Turing machine $M$ a cellular automaton $A$ such that every finite configuration of $A$ has an ultimately periodic evolution if and only if $M$, started with any instantaneous description, halts. For Theorem 9 the source gives only the remark that it "has actually been proved in the proof of theorem 5".

## Depends on

- [Culik–Yu classes of cellular automata](culik-yu-classes-of-cellular-automata.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of a Turing machine from every instantaneous description is undecidable](halting-from-every-instantaneous-description-is-undecidable.md)
- [Quiescence of all finite configurations and Culik–Yu Class One membership are undecidable](finite-configurations-evolving-to-quiescence-is-undecidable.md)

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Definition 2 (p. 184), Theorem 8 and its proof (p. 185) and Theorem 9 and its proof (p. 186).
