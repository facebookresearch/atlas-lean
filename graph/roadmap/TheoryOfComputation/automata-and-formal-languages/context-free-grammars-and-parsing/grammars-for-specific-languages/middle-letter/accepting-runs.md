# Count the accepting instruction histories of a given length

From the initial scan state, sum the numbers of accepting continuations over the actual
successor lists. At clock zero count one only for a halted configuration with no unread input.
The count is of paths, not just distinct endpoints. A stationary transition costs one step.

## Sources

- Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.6.3, pp. 118–119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text gives the nondeterministic table; the count of accepting histories is defined here.
