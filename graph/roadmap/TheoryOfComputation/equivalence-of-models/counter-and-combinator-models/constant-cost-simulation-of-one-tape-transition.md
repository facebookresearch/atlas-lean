# Constant-cost simulation of one tape transition

Fix a machine $M$. There is a term $\mathsf{trans}_M$ for its transition function. If $M$ makes one transition from a configuration $C$ to $D$, then, for a continuation value $k$, the simulator reduces as follows:

$$
\mathsf{trans}_M\,k\,\ulcorner C\urcorner_M
\longrightarrow^{O(1)}
\mathsf{trans}_M\,k\,\ulcorner D\urcorner_M.
$$

The cost bound is for one transition of $M$: it depends on the fixed machine, not on the input or the lengths of the tape words.

## Depends on

- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Recursion and stopping in the transition simulator](recursion-and-stopping-in-the-transition-simulator.md)
- [Prefixing a Scott word in constant time](prefixing-a-scott-word-in-constant-time.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (case analysis, the character operation, the continuation and the constant per machine step).
- Yannick Forster, Fabian Kunze and Marc Roth, [“The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space”](https://doi.org/10.1145/3371095), POPL 2020, §5, p. 27:14, first two paragraphs (the closed weak simulation).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, Lemma 5.3 (the one-transition reduction).
