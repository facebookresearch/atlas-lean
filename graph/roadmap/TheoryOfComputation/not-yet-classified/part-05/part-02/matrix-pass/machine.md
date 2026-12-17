# Local read-only-input, binary-work-tape directory machine

A finite control inspects the current input symbol (none at the end) and work bit. It halts
with one answer, or supplies a new control, replacement work bit and two head directions.
An absent direction stays; false goes left and true goes right, clamped at either boundary.
The input includes the length and the gate query, never the circuit's data valuation.

## Sources

- Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies circuits by querying their descriptions. The bounded directory machine is defined here.
