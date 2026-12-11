# Space accounting for intermediate simulation terms

Forster, Kunze and Roth account for the largest term reached during the simulation, not just the sizes of the terms that encode successive configurations.

## Expansion

Track the intermediate terms when the input is converted, when an encoded configuration is updated and when the output is extracted. Separate the substitutions in the linear-length sequences from the fixed overhead for the machine. Account for the size of the terms in the de Bruijn representation used to measure space. The target is the intermediate-term estimate used in the proof of Theorem 5.1, not a space bound inferred from the number of β-steps.

## Depends on

- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)
- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)

## Proof depends on

- [Building the Scott-encoded initial configuration](building-the-scott-encoded-initial-configuration.md)
- [Constant-cost simulation of one tape transition](constant-cost-simulation-of-one-tape-transition.md)
- [Extracting a Scott word from a final configuration](extracting-a-scott-word-from-a-final-configuration.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, [“The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space”](https://doi.org/10.1145/3371095), POPL 2020, §5, p. 27:14, the space argument immediately before Theorem 5.1.
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §§4–5 (the reductions inspected in that argument).
