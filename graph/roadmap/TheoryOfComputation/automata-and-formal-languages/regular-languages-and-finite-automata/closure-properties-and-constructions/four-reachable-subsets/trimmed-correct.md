# Removing the four unreachable subsets preserves exactly the accepted language

For every finite binary input, the four-state trimmed DFA accepts if and only if the original
three-state epsilon-NFA accepts. Furthermore, any two distinct trimmed states have different
future acceptance behavior, witnessed by the empty word, $b$, or $ab$.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §2.5, pp. 47–48, asserts language preservation for the four retained subsets. The short distinguishing suffixes and pairwise distinguishability are verified here.
