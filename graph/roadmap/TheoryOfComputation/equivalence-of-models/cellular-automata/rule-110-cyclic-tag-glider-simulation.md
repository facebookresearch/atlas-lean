# Cook's cyclic-tag simulation by Rule 110 gliders

Take a tag system and its initial tape in the Turing-machine emulation of Cook's Section 2.1, and form its [cyclic-tag representation](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md) as in Section 2.2. Pad the tag alphabet with unused symbols so that its size is a multiple of six. Encoding each tag symbol by a one-hot binary word makes every cyclic appendant length a multiple of six, including the empty appendants. The unused symbols are never read on the encoded run and do not change that run.

Cook's construction realizes this computation with the [Rule 110 glider packets](rule-110-glider-packets.md) in a [periodic-background input](rule-110-periodic-background-inputs.md). The finite middle represents the initial tape, the periodic right-hand sequence represents the cyclic appendant list, and the periodic left-hand sequence supplies ossifiers. At successive simulated steps a prepared leader consumes the front tape bit. For a nonempty appendant, $Y$ accepts and appends it, while $N$ rejects it. For an empty appendant a prepared short leader produces a rejector on either bit; appending the empty word and rejecting it give the same tape update. The next raw leader absorbs the acceptor or rejector and becomes prepared, advancing to the next appendant in either case. Accepted moving data crosses the remaining tape and is ossified into new tape data at its end. This realizes the successive cyclic-tag tape updates, with the time between updates determined by the glider construction, not one cellular-automaton step per tag step.

The construction includes the following compatibility requirements, rather than assuming that an abstract collision table is automatically realized by rule 110:

- Crossing phases and absolute separation are those of [preservation of data spacing](rule-110-preservation-of-data-spacing.md).
- The short ossification reaction of Section 3.2.4 is used. Newly created tape gliders satisfy the same crossing spacing constraints as the initial tape.
- The up-distance calculations for leaders and rejected appendants require appendant lengths divisible by three; the over-distance calculations require them even. Alphabet padding gives both requirements.
- Empty appendants use the short leaders of Figure 15, not the nonempty-appendant calculation with a negative number of standard components.
- The left stream is spaced using the timing bound of the tag-derived [glider construction](one-dimensional-glider-systems.md), and its first ossifier is explicitly aligned with the first invisible glider.

This is the tag-derived construction used in Cook's universality proof. It does not assert that every arbitrary cyclic tag system, glider arrangement, or finite-support Rule 110 input satisfies those conditions.

## Depends on

- [Tag systems and cyclic tag systems](../tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Tag systems emulate Turing machines](../tag-systems/tag-systems-emulate-turing-machines.md)
- [Cyclic tag systems emulate tag systems](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Glider packets for the Rule 110 simulation](rule-110-glider-packets.md)
- [Periodic-background input encodings for Rule 110](rule-110-periodic-background-inputs.md)

## Proof depends on

- [Cyclic tag systems emulate tag systems](../tag-systems/cyclic-tag-systems-emulate-tag-systems.md)
- [Preservation of data spacing in Rule 110 crossings](rule-110-preservation-of-data-spacing.md)

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Sections 2.1–2.3 (tag-derived input and the timing bound), Section 4.1 and Figures 12–14 (simulation), Sections 4.2–4.4 (all phase and separation checks), Figure 15 (empty appendants), and Section 4.5, p. 37 (padding the alphabet to meet the divisibility requirements).
