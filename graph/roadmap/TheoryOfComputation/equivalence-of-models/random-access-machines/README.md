# Random-access machines

- [RAM addressing mode](ramaddr.md)
- [RAM store destination](ramdest.md)
- [RAM instruction](raminstr.md)
- [RAM state](ramstate.md)
- [Value of a RAM operand](ram-resolve.md)
- [Register written by a RAM store](ram-dest-index.md)
- [One step of a RAM machine](ram-step.md)
- [Initial RAM state](ram-init.md)
- [Bounded execution of a RAM machine](ram-exec-n.md)
- [Output of a RAM machine](ram-eval.md)
- [A RAM step is sticky at halting states](ram-step-sticky.md)
- [RAM execution is stable once halted](ram-exec-n-stable.md)
- [RAM execution stays at its halted state](ram-exec-n-eq-of-halted.md)
- [Output membership for RAM machines](mem-ram-eval-of-halted.md)
- [RAM-decidable predicate](ramdecidable.md)

## Cook–Reckhow time bounds

The [accumulator RAM](ram-eval.md) above takes its input in natural-number registers and returns the accumulator. Cook and Reckhow instead use signed integer registers, a `READ` instruction, and a printed decision. Their multitape bounds concern words over a finite alphabet, rather than the Boolean-string [deterministic time classes](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md).

- [Quadratic-time multitape simulation of a logarithmic-cost RAM](logarithmic-ram-to-multitape.md)
- [Cubic-time multitape simulation of a constant-cost RAM](constant-ram-to-multitape.md)
- [Additive RAM simulation of a multitape Turing machine](multitape-to-additive-ram.md)

### Models and proof ingredients

- [Cook–Reckhow RAM programs, instruction costs, and recognition](cook-reckhow-ram-model.md)
- [Multitape recognizers in the Cook–Reckhow simulation](cook-reckhow-multitape-recognizers.md)
- [Simulating RAM instructions by passes over a register table](register-table-simulation.md)
- [Space occupied by the RAM register table](register-table-space.md)
- [Linear speedup in the Cook–Reckhow simulation](multitape-speedup-for-ram-simulation.md)
- [Tape arrays in the RAM simulation](interleaved-array-access.md)
