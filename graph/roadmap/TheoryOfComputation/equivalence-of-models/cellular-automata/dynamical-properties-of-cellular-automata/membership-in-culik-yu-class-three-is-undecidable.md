# Membership in Culik–Yu Class Three is undecidable

For one-dimensional cellular automata it is undecidable whether a given automaton is in Class Three.

The classes are the [Culik–Yu classes](culik-yu-classes-of-cellular-automata.md); a cellular automaton is given by its finite state set, finite neighborhood, local rule table and distinguished quiescent state.

**Theorem (Culik and Yu, Theorem 12).** It is undecidable whether a given cellular automaton is in Class Three.

In the proof the source describes, for a Turing machine $M$ with a single head and a one-way infinite tape, a cellular automaton $A(M)$ whose segments of nonquiescent cells have two tracks, one simulating the computation of $M$ and the other that of a universal Turing machine $U$, and concludes that $M$ halts on input $\varepsilon$ if and only if $A(M)$ is in Class Three.

## Depends on

- [Culik–Yu classes of cellular automata](culik-yu-classes-of-cellular-automata.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Remarks

The source's claims beyond the statement above. Culik and Yu, Section 5: "Theorem 10. A cellular automaton that simulates the computation of a universal Turing machine is not in Class Three. A universal cellular automaton is not in Class Three." The source's proof is "Obvious."

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Definition 3 and the sentence after it (p. 186), Theorem 10 (p. 186) and Theorem 12 and its proof (pp. 186–187).
