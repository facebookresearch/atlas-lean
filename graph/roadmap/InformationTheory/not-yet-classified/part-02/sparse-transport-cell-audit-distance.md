# Sparse marginal tables hide a marked cell exactly along an affordable alternating return

Two finite, labeled axes carry nonnegative integer contingency counts. Row totals and column
totals are trusted. The two explanations must each use at most $s$ nonzero cells; individual
cell readings are available except on a specified family of cells where disagreement is allowed.
A pair of such tables with a strictly higher marked entry in the first exists exactly when
one can select disjoint forward and backward sets of allowed cells, each of size at most $s$,
including the marked entry forward, so that its column can return to its row by alternating
backward and forward selected cells. Repeated visits are permitted: the budget counts distinct
cells, not flow units or path length. With hidden faults, one common reported table
can hide an increase exactly when the forward and backward cells fit inside the original
free cells and the union of two permitted fault masks, one for each explanation.
The witness gives genuine integer populations with the
same marginals, without assuming either set of margins in advance.

## Sources

- Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of 16 August 2024, §23.3.1, Remark 23.2(1), p. 451, for support-based confusability. Proved here: a marked-cell obstruction under simultaneous marginal, sparsity and audit constraints. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
