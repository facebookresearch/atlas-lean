# Evaluate after obtaining the row count from the directory itself

Only an upper width for the binary size field is supplied. Run the size queries, decode the
word, then run the matrix evaluator at that exact gate count. Charge also for consuming all
size bits and dispatching the evaluator.

## Sources

- Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies circuits by querying their descriptions. This algorithm obtains the row count by reading the size bits.
