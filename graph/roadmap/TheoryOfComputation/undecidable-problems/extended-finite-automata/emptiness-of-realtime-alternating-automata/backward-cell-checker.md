# Realizing the backward cell check with one counter

Specify how to construct, from the finite description of a deterministic
machine running on empty input in the left-end convention, the finite control
of a unary realtime alternating one-counter automaton that checks a cell of
its tape. The automaton's counter is a cell address $C$; its
finite control holds a claimed record $s$, either a tape symbol or the pair
of a state and a scanned symbol. The starting claim is the halting state
paired with the permanent left marker at address $0$.

## Checking a claim

The two letters of a stage check one step of the simulated run in reverse.
At an interior cell $C\geq 1$, the first letter triggers an existential guess
of three predecessor records $(s_{-1},s_0,s_1)$ whose local update is $s$.
At that same interior cell, the second letter triggers three universal
branches: for each $d\in\{-1,0,1\}$, check $s_d$ at address $C+d$.
At $C=0$, specify the predecessor test and its branches separately; no branch
may refer to a tape cell to the left of the marker.

The input, not the finite control, records how many stages remain. If the
right end-marker occurs at a stage boundary (including on empty input), test
the claim against the record at that address in the initial configuration. If
the input ends after the first letter of a pair, specify the end-marker
transitions and prove that acceptance of such a word implies that the
simulated machine halts on empty input.
Verify both cases under alternating acceptance, with two automaton steps per
marked input symbol.

## Depends on

- [The left-end convention for the simulated machine](left-end-halting-convention.md)
- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)

## Proof depends on

- [A three-cell update for the simulated tape](local-tape-cell-update.md)

## Sources

- Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), §2, pp. 22:3–22:4: realtime acceptance and the backward checking algorithm in the proof of Theorem 2.1 ([arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
