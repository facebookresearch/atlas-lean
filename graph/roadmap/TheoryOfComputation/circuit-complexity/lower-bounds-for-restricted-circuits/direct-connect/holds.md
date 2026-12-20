# Depth-limited truth of an addressed gate

Lookup a signed input literal directly on the valuation $x$. At an or-gate some wired child
must hold; at an and-gate every wired child must hold. Descending an edge consumes one level.
A nonliteral at depth zero is false, so use a budget sufficient to evaluate all internal gates.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The depth-limited evaluator is defined here.
