# Transitions for an optional zero between two ones

States are numbered zero through three. The initial state can skip any bit or choose a one;
state one then advances on zero or silently; state two requires one; the final state skips
any remaining bits. Each edge records its label and destination, with no label for a silent edge.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.4.1, state diagram on p. 35. We number its four states from zero and retain each individual edge to distinguish the computations merged by set-valued evaluation.
