# Nondeterministic source of the eight-row subset table

The binary epsilon-NFA starts at zero and accepts at one, with $a$ false and $b$ true. Its
single silent edge goes from zero to one, so the empty word is accepted although the start and
final states are different.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, pp. 44–45. The three-state example is represented with the native epsilon closure and a zero-based renumbering rather than its one-based labels.
