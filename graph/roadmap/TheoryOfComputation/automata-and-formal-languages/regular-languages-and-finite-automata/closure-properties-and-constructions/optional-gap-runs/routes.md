# Enumerate completed traces through a given step budget

From state $q$ enumerate all labelled edge traces ending in state three using at most $k$
edges, including a silent edge as a step. A trace may stop at three without using the entire
budget. No rejecting or unfinished branch is counted.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.4.1, computation tree on p. 36 and accepting branches on p. 37. This bounded enumeration of completed traces is defined here for arbitrary inputs.
