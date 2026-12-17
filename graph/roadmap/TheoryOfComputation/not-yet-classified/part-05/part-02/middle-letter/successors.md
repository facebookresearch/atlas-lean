# One physical step on an unread suffix and a real stack

A configuration contains the phase bit, unread word and stack. Empty stack means halt, with no
successor; it accepts only when the unread word is empty too. Otherwise apply exactly one table
entry to the lookahead and top, allowing a stationary head. Divergent self-loops remain present.

## Sources

- Maheshwari–Smid, 29 August 2024, §3.6.3, p. 119 and §3.5, pp. 114–115, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses the source's lookahead/stay convention rather than a free epsilon move at arbitrary input positions.
