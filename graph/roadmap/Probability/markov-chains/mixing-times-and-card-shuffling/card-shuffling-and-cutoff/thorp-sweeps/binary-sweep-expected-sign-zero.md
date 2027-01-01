# Mean of the sign of a binary coordinate sweep

The statement that, for every $d\ge 1$, the random permutation $\Pi$ of the slots $\{0,1\}^d$ obtained by one binary coordinate sweep satisfies $\mathbb E[\operatorname{sgn}(\Pi)]=0$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Sign and the alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and §7, the sign argument preceding the Plancherel bound. Theorem 1.1: "The sign representation is annihilated." Section 7: "Its sign coefficient is zero: the sign of any one fair switch is independent of the remaining switches and has mean zero." The source is an unrefereed preprint.
- OpenAI Math, commit fd4aeeb2: [the second conjunct of the comparator challenge statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.lean#L95-L100) and of [`OAI.binary_sweep_contraction_and_mixing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BinarySweep/Main.lean#L10-L15); [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
