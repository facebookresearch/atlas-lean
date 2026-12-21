# Source decision after a bounded number of local steps

Start with the input on its read-only track, blank work tapes, and every simulated head at the
origin. Return the verdict after $T$ source transitions, or none if control is still live. A
halted state is held fixed for any remaining transitions.

## Sources

- Arora and Barak, 8 January 2007 joint draft, §1.2, Claim 1.9 and Remark 1.10, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source simulates a decision machine; freezing a halted state until the supplied horizon is the convention used here.
