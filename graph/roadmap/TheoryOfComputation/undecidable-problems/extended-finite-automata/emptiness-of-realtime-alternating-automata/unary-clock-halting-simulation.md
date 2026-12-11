# A unary clock for blank-input halting

From a deterministic single-tape machine $M$ in the left-end convention one
can effectively construct a realtime alternating one-counter automaton $A_M$
over the alphabet $\{u\}$. For every integer $n\geq 0$,

$$
A_M\text{ accepts }u^{2n}
\quad\Longleftrightarrow\quad
M\text{ halts on empty input after exactly }n\text{ steps}.
$$

The resulting automaton accepts some unary word if and only if $M$ halts on
empty input. Here the clock counts steps of the machine with the permanent
left marker and the unique halting state; the two end-markers read by $A_M$
are not letters of $u^{2n}$.

## Proof sketch

Initially the counter points to cell $0$ and the finite control claims that
the halting state scans the left marker. Each pair of letters takes that
claim back one time step: the automaton guesses predecessor records, then
branches universally to check them. After $n$ pairs, the claims are checked
against the initial configuration. Demirci et al. compare this backward
simulation with Theorem 3.4 of Chandra, Kozen and Stockmeyer's *Alternation*.

## Depends on

- [The left-end convention for the simulated machine](left-end-halting-convention.md)
- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)

## Proof depends on

- [Realizing the backward cell check with one counter](backward-cell-checker.md)

## Sources

- Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), proof of Theorem 2.1, pp. 22:3–22:4, including the comparison to reference [8], Theorem 3.4 ([arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
