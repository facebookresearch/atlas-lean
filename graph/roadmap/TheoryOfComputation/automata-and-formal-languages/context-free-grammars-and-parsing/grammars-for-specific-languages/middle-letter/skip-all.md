# Skipping every possible guess produces a genuine infinite branch

For any input, reach the pre-guess state on blank in exactly the input length in steps, with one
stack mark per consumed letter. Its successor list contains only the same configuration. Hence
on even an accepted input the nondeterministic machine need not halt along every branch.

## Sources

- Maheshwari–Smid, 29 August 2024, §3.6.3, p. 119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The stationary blank rules are retained rather than replaced by a halting reject state.
