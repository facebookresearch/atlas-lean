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
On the first letter, existentially guess three predecessor records
$(s_{-1},s_0,s_1)$ whose local update is $s$. On the second letter, take a
universal branch for each of the three claims: at an interior cell the branch
for $d\in\{-1,0,1\}$ checks $s_d$ at address $C+d$. At cell $0$ the check
must respect the left end rather than referring to a negative tape address.
The number of remaining stages is carried by the input, not stored in the
finite control. When the stages end, the claim is tested against the record
at that address in the initial configuration.

An expansion specifies these transitions, including the branch at address
zero and the end-marker transitions when the input ends at or between stage
boundaries. It verifies the cell checks under existential and universal
acceptance, with two automaton steps per marked input symbol.

## Depends on

- [The left-end convention for the simulated machine](left-end-halting-convention.md)
- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)

## Proof depends on

- [A three-cell update for the simulated tape](local-tape-cell-update.md)

## Sources

- Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), §2, pp. 22:3–22:4: realtime acceptance and the backward checking algorithm in the proof of Theorem 2.1 ([arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
