# The witness register detects valid counter-machine runs

Start the six-register simulation at the bottom symbol, representing the state $1$ and two zero counters. For every finite word of machine-table entries read bottom up, its witness register $w$ is nonzero if and only if those entries, in reading order, form a valid run of the two-counter machine from $(1,0,0)$. Validity requires the correct source state and both correct zero-test bits at every step. The empty word is valid.

**Proof sketch.** Boiret, Piórkowski and Schmude induct on the number of entries read. The empty run has a nonzero witness. Once the witness is zero, it stays zero because each update multiplies its old value. After a valid prefix of length $m$, each counter lies between $0$ and $m$: it started at zero and increases by at most one per step. At this point the zero-test register holds

$$
Z_m(x)=\prod_{h=1}^{m}(x-h).
$$

For an entry requiring source state $i$, the state selector $P_i$ vanishes at every state number except $i$. For a counter of value $c$, a positive test contributes $c$ to the product, while a zero test contributes $Z_m(c)$. On the allowed interval the latter is nonzero at $0$ and zero at each positive counter value. Thus a first wrong state or counter test kills the witness; if all three tests match, every factor is nonzero and so is the new witness.

## Depends on

- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [The six-register transition simulation and its state selectors](six-register-transition-simulation.md)

## Proof depends on

None.

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, p. 48:13, the zero-test polynomials and induction on the witness register immediately before Lemma 19.
