# A unary A1CA detects when a Turing machine halts in exactly n steps

A computable map sends each Turing machine in left-end halting form to a realtime alternating one-counter automaton over a one-letter alphabet that accepts the word of length $2n$ exactly when the machine halts after $n$ steps, and that accepts some word exactly when the machine halts.

**Theorem.** There is a computable map sending each [left-end halting Turing machine](left-end-halting-turing-machines.md) $M$ to a [realtime alternating one-counter automaton](realtime-alternating-one-counter-automata.md) $A_M$ with input alphabet $\{u\}$ such that, for every $n \in \mathbb N$, $A_M$ [accepts](a1ca-accepts.md) $u^{2n}$ if and only if $M$, started on the empty tape, halts after exactly $n$ steps, and $A_M$ accepts some word if and only if $M$ halts when started on the empty tape.

## Depends on

- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)
- [Turing machines that halt on returning to the left end](left-end-halting-turing-machines.md)

## Proof depends on

None.

## Informally uses

- [Radius one on the half-line](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/marked-cell-left-bounded-step.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering and pages of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): the proof of Theorem 2.1, p. 22:3 (the automaton accepting $u^{2n}$ exactly when the machine halts in exactly $n$ steps, and its emptiness as a test for halting on the empty input), and pp. 22:3–22:4 (the backward simulation with the function $\mathrm{Next}_M$, whose idea the source credits to Theorem 3.4 of Chandra, Kozen and Stockmeyer). The source describes the alternating algorithm and leaves the formal automaton to the reader.
