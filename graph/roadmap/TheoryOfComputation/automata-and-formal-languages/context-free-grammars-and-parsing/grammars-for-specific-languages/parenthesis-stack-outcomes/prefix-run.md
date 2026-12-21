# Exact remaining input and marker stack after a safe prefix

Starting with $h$ markers above the bottom and consuming a safe prefix $p$ of a word $ps$,
exactly $|p|$ transitions leave $s$ unread. The resulting marker count is $h$ plus the number
of opens in $p$, minus its close count. Natural subtraction is truncated at zero; the prefix
condition ensures that no underflow occurs. No part of the arbitrary suffix has been touched.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.6.1, pp. 116–117, identifies stack height with the excess of opens while scanning a well-formed prefix. This is the clocked invariant with an arbitrary starting height.
