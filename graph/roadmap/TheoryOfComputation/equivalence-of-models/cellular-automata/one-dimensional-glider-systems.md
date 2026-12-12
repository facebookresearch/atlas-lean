# One-dimensional glider systems

A *glider system* has finitely many particle types. Each type has a fixed velocity on the real line. A configuration specifies particles, their types and positions. Between collisions the particles move at their assigned velocities; when two meet, a fixed collision table replaces them by zero or more particles emerging from that position. Cook specifies collision outcomes only for collisions separated by at least a fixed positive time or distance $\varepsilon$, excluding an accumulation of infinitely many collisions in finite time. His construction below uses separated collisions, not arbitrary initial arrangements.

For the [cyclic tag systems](../tag-systems/tag-systems-and-cyclic-tag-systems.md) used in Cook's construction, the finite tape is a row of stationary *tape-data* particles, with the front on the right and the end on the left. A periodic stream from the right carries leaders followed by the bits of successive appendants. A leader consumes the front tape bit: on $N$ it produces a rejector that erases that appendant, and on $Y$ it produces an acceptor that turns its bits into moving data. An acceptor or rejector is absorbed by the next leader. Moving data passes through the remaining tape and meets *ossifiers* coming from the left, which convert it to stationary tape data at the end.

The nonzero velocity of the ossifiers makes their spacing a genuine constraint. Cook obtains a bound on the time between emerging moving-data particles for the tag-system-derived constructions with nonempty tag appendants; he uses that bound to place a fixed periodic stream of ossifiers. This is not a claim that arbitrary cyclic tag systems or arbitrary glider arrangements satisfy the spacing condition.

## Depends on

- [Tag systems and cyclic tag systems](../tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Proof depends on

None.

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 2.3, pp. 8–11, footnote 6 and Figure 2: particle types, velocities, collision separation, the tape/leader/acceptor/rejector/ossifier construction, and its timing condition.
