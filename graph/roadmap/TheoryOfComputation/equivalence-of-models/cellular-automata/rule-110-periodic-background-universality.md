# Rule 110 is universal with periodic-background inputs

The [elementary rule 110 automaton](elementary-cellular-automata-and-wolfram-numbers.md) can emulate Turing-machine computations using [periodic-background inputs](rule-110-periodic-background-inputs.md). For a fixed simulated Turing machine, its program and finite tape data can be encoded effectively in a finite middle region between fixed left and right periodic patterns, and the evolution of rule 110 encodes its computation. Taking a universal Turing machine fixes the two periodic backgrounds once and for all, while varying the middle encodes its program and data.

The emulation passes through [tag systems](../tag-systems/tag-systems-emulate-turing-machines.md), their [cyclic-tag representation](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md), and [Cook's Rule 110 glider simulation](rule-110-cyclic-tag-glider-simulation.md). This is universality with an infinite periodic environment. It does not state universality from a finite-support configuration, nor a polynomial simulation-time bound.

## Depends on

- [Elementary cellular automata and Wolfram numbers](elementary-cellular-automata-and-wolfram-numbers.md)
- [Periodic-background input encodings for Rule 110](rule-110-periodic-background-inputs.md)
- [Tag systems and cyclic tag systems](../tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Proof depends on

- [Tag systems emulate Turing machines](../tag-systems/tag-systems-emulate-turing-machines.md)
- [Cyclic tag systems emulate tag systems](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Cook's cyclic-tag simulation by Rule 110 gliders](rule-110-cyclic-tag-glider-simulation.md)

## Remarks

The source's claims beyond the statement above. Cook states: "As discussed in Section 2.3, given a fixed repeating pattern to the left and right, it is undecidable whether a given finite initial condition will lead to periodicity in Rule 110's behavior." (Section 4.6, p. 37.) He also asks: "Given an initial middle segment, will there ever be an F?" (same section, p. 37.) These are his periodicity and glider-occurrence decision problems under the fixed-background convention, not claims about all-zero backgrounds or the disappearance of a finite-support configuration. The periodicity assertion is retained as the source's exact claim, without adding a particular whole-orbit or shift-periodicity formula that the source does not specify.

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 1 (universality), Sections 2.1–2.3 (Turing machines, tag systems, cyclic tag systems and glider systems), especially p. 11 (a fixed universal machine, finite program encoding and fixed repeating patterns), Section 4 (Rule 110 realization), and Section 4.6, p. 37 (the quoted decision problems).
