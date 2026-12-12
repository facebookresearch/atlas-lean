# BC± characterizes unary polynomial-time functions

A function $g:\mathbb N\to\mathbb N$ is computable by a Turing machine in time polynomial in the bit length of its input **if and only if** it is definable in $\mathrm{BC}^{\pm}$ as $g(n:)$, with one normal input and no safe inputs. Both input and output use binary numerals, with zero represented by the empty word. “Unary” refers to the number of arguments, not to the encoding.

For soundness, the interpretation gives a closed light affine term of type $\mathrm{BINT}\multimap §^k\mathrm{BINT}$ for some fixed $k$. Polynomial-time normalization computes its numeric value. Completeness runs in the other direction: for each unary polynomial-time machine computation there exists a definition in the algebra computing the same output on every input. The characterization does not prescribe a padding size, a choice of symbol codes, or a particular decoding table for that definition.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Proof depends on

- [Light affine interpretation of the two extra BC± constructs](light-affine-interpretation-of-bc-plus-minus.md)
- [Polynomial-time normalization in light affine logic](light-affine-polynomial-time-normalization.md)
- [Polynomial clocks measured by binary input length](binary-length-polynomial-clocks.md)
- [Block layout of a padded initial configuration](clock-padded-initial-configuration.md)
- [A machine move permutes a complete six-block window](safe-transition-on-encoded-configurations.md)
- [Iterating a safe step by the length of a normal input](linear-safe-iteration-of-machine-transitions.md)
- [Numeric output of an encoded final configuration](extracting-a-binary-output-from-a-configuration.md)
- [Realizing the encoded Turing-machine simulation in BC±](realizing-the-encoded-machine-simulation-in-bc-plus-minus.md)

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Theorem 13 (p. 211) for the equivalence, Section 5.1 for the interpretation, and Sections 5.2–5.8 for the machine-simulation argument.
