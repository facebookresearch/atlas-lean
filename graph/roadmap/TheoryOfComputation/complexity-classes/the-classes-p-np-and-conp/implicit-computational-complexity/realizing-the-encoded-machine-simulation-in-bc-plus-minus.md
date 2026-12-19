# Realizing the encoded Turing-machine simulation in BC±

For a fixed Turing machine computing a unary numeric function in time polynomial in the input's binary length, the completeness argument needs more than a description of the tape. It needs definitions in $\mathrm{BC}^{\pm}$ that initialize the tape from a normal input, advance an encoded configuration in a safe argument, and extract the numeric output. The three definitions must use the same encoding: after the clocked iteration, extraction must give the machine's output on every input, including zero (the empty binary word).

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)
- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)

## Proof depends on

- [Polynomial clocks measured by binary input length](binary-length-polynomial-clocks.md)
- [Block layout of a padded initial configuration](clock-padded-initial-configuration.md)
- [A machine move permutes a complete six-block window](safe-transition-on-encoded-configurations.md)
- [Iterating a safe step by the length of a normal input](linear-safe-iteration-of-machine-transitions.md)
- [Numeric output of an encoded final configuration](extracting-a-binary-output-from-a-configuration.md)

## Expansion

1. **Initialization.** Give a definition with one normal input that emits the state and symbol blocks in the specified tape order. Prove that the supplied blank padding leaves both neighbors present at every move whose local rule reads them, including on empty input.
2. **Transition.** Give a definition with one safe configuration argument. Prove that on every reachable encoding it simulates one machine move and preserves the encoding needed for the next step. Justify iteration for the chosen clock, including inputs on which the machine halts before the clock expires.
3. **Extraction.** Give a definition with one normal configuration argument and prove that on reachable final configurations it returns the specified binary output, including empty output. If the flag-and-case scan is used, justify the actions for complete and incomplete blocks under the restricted case rule; the semantic output specification alone gives no such construction.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Convention 2 (p. 199) for bit order, Sections 4.1–4.2 for the permitted constructs, and Sections 5.2–5.8 (pp. 215–217) for the clock, configuration, transition, initialization, extraction and their intended composition.
