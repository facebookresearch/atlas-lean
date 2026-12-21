# Positive density for random bipartite expansion, uniformly in graph size

Fix an integer $D\ge3$. For every positive integer $N$, draw a uniform table of $D$ right
neighbors for each of $N$ left vertices, independently with replacement and with $N$ right
vertices. With probability at least $1/2$, every set $S$ containing no more than
$\lfloor N/(36D^D)\rfloor$ left vertices reaches at least $(D-2)|S|$ distinct right neighbors.
The density $1/(36D^D)$ is independent of $N$. This explicit constant comes from a containment
union bound; no restriction on the right degrees or distinctness of labels is imposed.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, Theorem 4.4, pp. 82–83, states existence of some α>0; its repeat-count proof takes α=1/(e³D⁴). The explicit density 1/(36D^D) is proved here by containment counting for D≥3, all N>0, with simultaneous expansion up to floor(αN).
