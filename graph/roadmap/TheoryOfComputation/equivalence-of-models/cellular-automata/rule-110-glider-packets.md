# Glider packets for the Rule 110 simulation

Use [rule 110](elementary-cellular-automata-and-wolfram-numbers.md) and Cook's standard *ether*, the spatially periodic background of horizontal period $14$ depicted in his Figure 4. A glider is a localized pattern in this ether that repeats after a time interval with a horizontal displacement. The patterns $A$, $C_2$ and $\overline E$ mean the specific patterns in that figure, not arbitrary particles with the same velocity. Their respective (time, displacement) periods are $(3,2)$, $(7,0)$ and $(30,-8)$ (Figure 5); $A^4$ is four closely packed copies of $A$.

Cook measures relative positions by *up distance*, comparing associated diagonal rows of ether triangles, and *over distance*, comparing associated vertical columns. Distances involving $\overline E$ are read modulo $6$ and $4$, respectively. Between $C$ gliders the over distance can instead be an absolute integer: $C_2\;k\;C_2$ means exactly $k+1$ vertical columns of ether between the two gliders, each associated with its nearer column. Between $A$ gliders an absolute up distance $k$ similarly means $k+1$ diagonal rows of ether between them; this distance notation is different from $A^n$, which denotes $n$ closely packed gliders.

The [glider-system](one-dimensional-glider-systems.md) roles are represented by these packets:

- A tape bit is four $C_2$ gliders. The three consecutive absolute over spacings are $(18,18,14)$ for $Y$ and $(18,10,14)$ for $N$ (Figure 12 and Section 4.3).
- A moving bit is four $\overline E$ gliders whose first and third spacings are the same for $Y$ and $N$. For $N$, the last two gliders are displaced by eight $A$ units farther from the first two than for $Y$, where an $A$ unit is the period vector $(3,2)$. This is a displacement by a period vector, not a change of the modular up distance.
- An ossifier is four $A^4$ gliders. Its short collisions turn a moving-bit packet into the corresponding tape-bit packet; the larger moving-data gap becomes the smaller tape-data gap.
- A *prepared leader* is the eight-$E$-glider arrangement of Figure 12. Its collision with a tape bit yields a rejector $A^3$ for $N$, or an acceptor consisting of three $A$ gliders with consecutive absolute up distances $4$ and $1$ for $Y$, and two *invisible* $\overline E$ gliders that pass through tape data and ossifiers. The periodic right-hand sequence carries *raw leaders*, the forms in Figure 14: absorbing the preceding acceptor or rejector turns a raw leader into a prepared one.
- A table bit is two components, the patterns of Figure 13. Their separation is wider for $N$ and narrower for $Y$. The first component of a nonempty appendant is primary and the others are standard. For an empty appendant the right-hand sequence instead carries a *raw short leader*. Its absorption of the preceding signal produces the *prepared short leader* of Figure 15, which produces a rejector on either tape bit.

These are Cook's fixed bit patterns and phase conventions, with the packet arrangements specified by Figures 12–15. Merely assigning the listed velocities does not define their Rule 110 dynamics.

## Depends on

- [Elementary cellular automata and Wolfram numbers](elementary-cellular-automata-and-wolfram-numbers.md)
- [One-dimensional glider systems](one-dimensional-glider-systems.md)

## Proof depends on

None.

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 3, Figures 4–5, Sections 3.2.1–3.2.2 (measurements), Section 4.1 and Figures 12–14 (packets), Section 4.3, p. 30 (tape spacings), and Section 4.4.1, Figure 15 and pp. 34–35 (empty appendants).
