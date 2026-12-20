# One-state parenthesis table on an unread suffix and stack

An opening bit (false) pushes a marker (true) and advances. A closing bit (true) advances
and pops a marker, but on the bottom symbol (false) it pops without advancing. At the blank,
pop the bottom or, if a marker is on top, stay in place without changing it. The stack is top
first. An already empty stack is halted and held fixed for further clock observations.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.6.1, pp. 116–117, gives the six one-state instructions with the stack top written on the right. The unread suffix here records the head position.
