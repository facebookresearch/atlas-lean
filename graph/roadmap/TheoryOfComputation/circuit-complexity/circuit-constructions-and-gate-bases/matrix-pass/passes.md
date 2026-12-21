# Run simultaneous evaluation passes over the materialized circuit

Return all gate values and their scan charge. Initialize one false bit per slot; each pass
uses only the preceding vector, scans both incidence masks, and writes one result per row.
Run one pass per gate slot. The charged operations are indexed mask/bit inspections, fixed
Boolean work per inspection and vector writes; no precomputed ordering is requested.

## Sources

- polynomial evaluation construction for the converse of Arora–Barak, 8 January 2007 joint draft, §6.1, Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. Repeated passes implement the source's evaluation step when gate labels are not topological.
