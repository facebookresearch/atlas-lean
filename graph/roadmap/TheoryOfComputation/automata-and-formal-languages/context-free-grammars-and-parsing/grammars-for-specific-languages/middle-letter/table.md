# Transition table for guessing the central one

The state bit is false before the guess and true afterwards. The lookahead is a binary letter
or the final blank, and the top symbol is false for bottom and true for a counter mark. A
returned triple gives new state, whether to advance the head, and the replacement for the
popped symbol (top first). Only a one before the guess offers two instructions.

## Sources

- Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.6.3, pp. 118–119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source uses $b$ as the middle symbol and writes the top at the opposite end of the stack.
