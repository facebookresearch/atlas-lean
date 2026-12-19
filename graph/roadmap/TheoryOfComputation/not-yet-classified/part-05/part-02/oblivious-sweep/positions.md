# Physical head positions after a prefix of the movement log

Start all heads at cell zero. Apply up to $u$ logged movements, treating a left move at zero as
stationary, and return the input, work, and output cell indices in that order. Positions stop
changing once the log is exhausted. The movement log is an observation, not simulated storage.

## Sources

- position observation defined here for Arora–Barak, joint 8 January 2007 draft, §1.2, Remark 1.10, p. 21, <https://theory.cs.princeton.edu/complexity/book.pdf>.
