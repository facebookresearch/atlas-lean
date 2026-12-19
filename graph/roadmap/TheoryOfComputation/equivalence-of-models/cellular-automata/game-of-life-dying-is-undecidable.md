# It is undecidable whether a finite Game of Life configuration dies

The *Game of Life* is the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with
states $\{0, 1\}$ (dead and living; $0$ is quiescent), the Moore neighborhood $\{-1, 0, 1\}^2$,
and the local rule under which a living cell stays alive exactly when two or three of its eight
neighbors are alive and a dead cell becomes alive exactly when three of them are. A
[finite configuration](finite-periodic-and-garden-of-eden-configurations.md) *dies* if it
eventually becomes the all-$0$ (quiescent) configuration.

It is undecidable whether a given finite configuration of the Game of Life dies.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite Game of Life configurations that die exactly when a Turing machine halts](game-of-life-dies-iff-turing-machine-halts.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The reduction starts from halting of a Turing machine on the blank tape (the empty input); the
linked halting page states halting of codes on inputs, and the standard step from one to the
other (send a code $c$ and an input $n$ to a machine that writes $n$ on the blank tape and then
runs $c$) is what a good expansion links (proof prerequisite; not yet stated).

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33,
  2005: Section 2.6, Theorem 1 ("Game of Life is computationally universal. It is undecidable
  whether a given finite configuration dies."), credited there to Berlekamp, Conway and Guy,
  *Winning Ways for Your Mathematical Plays* II (Academic Press, 1982), the survey's reference
  [6].
