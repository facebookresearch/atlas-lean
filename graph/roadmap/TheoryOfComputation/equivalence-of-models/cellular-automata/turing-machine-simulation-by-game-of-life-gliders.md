# Turing machine simulation by Game of Life gliders

For every Turing machine $M$ one can effectively construct a finite configuration $c_M$ of the
*Game of Life* (the two-dimensional [cellular automaton](cellular-automata-on-z-d.md) with
states $\{0, 1\}$, the Moore neighborhood $\{-1, 0, 1\}^2$, and the local rule under which a
living cell stays alive exactly when two or three of its eight neighbors are alive and a dead
cell becomes alive exactly when three of them are) such that $c_M$ eventually becomes the
all-$0$ configuration if and only if $M$ halts on the blank tape. The construction encodes
$M$'s finite control and tape contents using gliders, glider guns, and their collisions: guns
fire streams of gliders that collide to perform the logic of $M$'s transition table, and the
construction's bookkeeping gliders vanish in finitely many steps exactly when $M$ halts.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)

## Sources

- E. R. Berlekamp, J. H. Conway and R. K. Guy, *Winning Ways for Your Mathematical Plays*,
  Volume 2, Academic Press, 1982, Chapter 25, "What Is Life?": the construction of finite Game
  of Life configurations, built from gliders, glider guns and their collisions, that simulate a
  given Turing machine and halt (die out) exactly when it halts on the blank tape.
- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science*
  334(1–3):3–33, 2005: Section 2.6, Theorem 1, crediting this construction to Berlekamp, Conway
  and Guy.
