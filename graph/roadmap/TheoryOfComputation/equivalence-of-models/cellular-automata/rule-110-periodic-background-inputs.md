# Periodic-background input encodings for Rule 110

A configuration of the [elementary rule 110 automaton](elementary-cellular-automata-and-wolfram-numbers.md) is a function $c:\mathbb Z\to\{0,1\}$. An input with periodic backgrounds consists of two nonempty finite binary words $u_L,u_R$ and a finite binary middle word $w$. Reading from left to right, the initial configuration is

$$
{}^\omega u_L\;w\;u_R^\omega.
$$

The left and right words are repeated indefinitely on their respective sides. The middle word $w$ occupies cells $0,\ldots,|w|-1$; the last copy of $u_L$ ends at cell $-1$, and the first copy of $u_R$ starts at cell $|w|$. This fixes the configuration and the phases of both backgrounds, including when $w$ is empty. The two periods need not be equal, and neither repeated background is required to be all zero.

In Cook's simulation, the left background supplies ossifiers and the right background supplies the cyclic appendant list. For a fixed simulated universal machine these backgrounds are fixed, while the middle encodes its program and data. This is the periodic-background input convention: it is not a finite-support configuration, which would require all but finitely many cells to be in one quiescent state.

## Depends on

- [Elementary cellular automata and Wolfram numbers](elementary-cellular-automata-and-wolfram-numbers.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)

## Proof depends on

None.

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 2.3, Figure 2 and pp. 10–11 (fixed repeating patterns and finite tape data), Section 4.4, pp. 30–31 (periodic right-hand sequence), and Section 4.6, p. 37.
