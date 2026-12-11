# Executing the encoded machine to its final configuration

Fix a machine $M$, an input whose initial configuration is $C$, and a continuation value $k$. If $M$ reaches its final configuration $D$ from $C$ in $n$ transitions, the transition simulator applied to $k$ and $\ulcorner C\urcorner_M$ reaches $k\,\ulcorner D\urcorner_M$ with cost linear in the run length. The simulator passes the encoded final configuration to $k$ rather than attempting another transition. This cost does not include preparing the input or extracting the output.

## Depends on

- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Recursion and stopping in the transition simulator](recursion-and-stopping-in-the-transition-simulator.md)
- [Constant-cost simulation of one tape transition](constant-cost-simulation-of-one-tape-transition.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (computing a final configuration from an initial one, with cost proportional to the number of machine steps).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, Corollary 5.4(1) (finite executions).
