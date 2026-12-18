# Finite Game of Life configurations that die exactly when a Turing machine halts

For every single-tape Turing machine $M$ one can effectively construct a finite configuration
$c_M$ of the *Game of Life* (the two-dimensional [cellular automaton](cellular-automata-on-z-d.md)
with states $\{0, 1\}$ (dead and living; $0$ is quiescent), the Moore neighborhood
$\{-1, 0, 1\}^2$, and the local rule under which a living cell stays alive exactly when two or
three of its eight neighbors are alive and a dead cell becomes alive exactly when three of them
are) such that $c_M$ eventually becomes the all-$0$ (quiescent) configuration if and only if $M$
halts on the empty input (the blank tape).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33,
  2005: Section 2.6, p. 11, the definition of a finite configuration that dies and the sentence
  before Theorem 1, which states this construction; Theorem 1 is credited there to Berlekamp,
  Conway and Guy, *Winning Ways for Your Mathematical Plays* II (Academic Press, 1982), the
  survey's reference [6].
