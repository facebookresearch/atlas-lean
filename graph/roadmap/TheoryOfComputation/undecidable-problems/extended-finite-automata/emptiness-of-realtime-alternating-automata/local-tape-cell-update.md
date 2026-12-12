# A three-cell update for the simulated tape

Let $M$ be a deterministic single-tape Turing machine in the left-end
convention. Write $Q$ for its finite set of states and $\Gamma$ for its finite
tape alphabet. The record $s_C^{(t)}$ at cell $C$ after $t$ steps is the tape
symbol at that cell, except that at the head it is the pair of the current
state and the scanned symbol. The record alphabet is the disjoint union
$D=\Gamma\sqcup(Q\times\Gamma)$.

There is a finite partial function $\mathrm{Next}_M:D^3\rightharpoonup D$
with the following property. Whenever the run makes a step from time $t$ to
$t+1$, at every interior cell $C\geq 1$ the function is defined on the actual
three neighboring records and satisfies

$$
s_C^{(t+1)}=\mathrm{Next}_M\bigl(s_{C-1}^{(t)},s_C^{(t)},s_{C+1}^{(t)}\bigr).
$$

The formula concerns only interior cells; cell $0$ has no left neighbor.

## Depends on

- [The left-end convention for the simulated machine](left-end-halting-convention.md)

## Proof depends on

None.

## Sources

- Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), proof of Theorem 2.1, p. 22:4, the displayed partial function and the separate case $C=0$ ([arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
