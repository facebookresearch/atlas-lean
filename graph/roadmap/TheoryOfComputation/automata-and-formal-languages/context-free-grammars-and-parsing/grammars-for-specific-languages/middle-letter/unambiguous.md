# Unambiguity of the two-state middle-letter machine

For every input and every clock there is at most one accepting instruction history. Exactly
one occurs if and only if the center is a one between equal-length halves and the clock is one
more than the input length. This is not deterministic execution: other branches can reject or
loop forever on the very same word.

## Sources

- proved here from the explicit transition table in Maheshwari–Smid, 29 August 2024, §3.6.3, p. 119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source asserts recognition and describes the guess; it does not state the path-count formula.
