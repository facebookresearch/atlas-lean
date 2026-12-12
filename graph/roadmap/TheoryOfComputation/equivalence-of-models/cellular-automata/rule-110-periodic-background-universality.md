# Rule 110 is universal with periodic-background inputs

For every deterministic [single-tape Turing machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) $M$ over $\{0,1\}$, nonempty binary words $u_L,u_R$ can be computed from $M$, and a finite binary middle word $w$ can be computed from each configuration of $M$ whose tape has finitely many cells different from $0$. Started from the [periodic-background input](rule-110-periodic-background-inputs.md) ${}^\omega u_L\,w\,u_R^\omega$, the [elementary rule 110 automaton](elementary-cellular-automata-and-wolfram-numbers.md) carries out the cyclic-tag run that emulates $M$ from that configuration, through [Cook's glider simulation](rule-110-cyclic-tag-glider-simulation.md). The right-hand periodic word encodes $M$'s transition table through the cyclic appendant list; the left-hand period supplies ossifiers at spacing chosen for that system. The middle word encodes the machine configuration, not its transition table.

Taking a fixed [universal Turing machine](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/state-symbol-complexity-of-universal-turing-machines.md) fixes the two periodic backgrounds once and for all. In this case the simulated program and its data are on that machine's tape, so varying the middle word alone encodes them.

The emulation passes through [tag systems](../tag-systems/tag-systems-emulate-turing-machines.md), their [cyclic-tag representation](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md), and [Cook's Rule 110 glider simulation](rule-110-cyclic-tag-glider-simulation.md). This is universality with an infinite periodic environment. It does not state universality from a finite-support configuration, nor a polynomial simulation-time bound.

## Depends on

- [Elementary cellular automata and Wolfram numbers](elementary-cellular-automata-and-wolfram-numbers.md)
- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [State-symbol complexity and strong, semi-weak, and weak universality](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/state-symbol-complexity-of-universal-turing-machines.md)
- [Periodic-background input encodings for Rule 110](rule-110-periodic-background-inputs.md)
- [Tag systems and cyclic tag systems](../tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Cook's cyclic-tag simulation by Rule 110 gliders](rule-110-cyclic-tag-glider-simulation.md)

## Proof depends on

- [Tag systems emulate Turing machines](../tag-systems/tag-systems-emulate-turing-machines.md)
- [Cyclic tag systems emulate tag systems](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Cook's cyclic-tag simulation by Rule 110 gliders](rule-110-cyclic-tag-glider-simulation.md)

## Remarks

The source's claims beyond the statement above. Cook states: "As discussed in Section 2.3, given a fixed repeating pattern to the left and right, it is undecidable whether a given finite initial condition will lead to periodicity in Rule 110's behavior." (Section 4.6, p. 37.) He also states: "So another specific example of an undecidable question for Rule 110 is: Given an initial middle segment, will there ever be an F?" (Section 4.6, p. 37.)

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 1 (universality), Sections 2.1–2.3 (Turing machines, tag systems, cyclic tag systems and glider systems), especially p. 11 (a fixed universal machine, finite program encoding and fixed repeating patterns), Section 4 (Rule 110 realization), and Section 4.6, p. 37 (the quoted decision problems).
