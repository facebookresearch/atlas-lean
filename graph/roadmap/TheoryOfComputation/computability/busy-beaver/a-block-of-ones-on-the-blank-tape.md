# A block of ones on the blank tape

This is the statement that for every $x \ge 1$ there is a Busy Beaver machine with $x + 1$ working states that, started on the blank tape, halts with
exactly $x + 1$ ones on its tape, in consecutive cells, and with its head on the rightmost of them.

Write $M_x^0$ for such a machine.

## Expansion

Statement prerequisites:

- [Busy Beaver machine](machine.md)
- [Halting on the blank tape](halts.md)
- [Number of ones after $t$ steps](ones-at.md)

## Sources

- T. Radó, "On non-computable functions", *Bell System Technical Journal* 41(3):877–884, 1962: Section V, the machine $M_x^0$ in the proof
  of the Theorem (p. 881), which "prints on an all-zero tape $x + 1$ consecutive ones and stops under the right-most one of these ones".
