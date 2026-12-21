# Every table entry computes the native one-symbol transition

For each of the eight three-bit masks and either input letter, the decoded next mask equals
the union of the silent closures of the one-letter successors of the states already present.
No reachable-state or closure hypothesis is imposed on the mask.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, p. 46, displayed subset construction and its worked sixteen entries. Here each is checked against the actual epsilon-NFA step rather than a second copy of the table.
