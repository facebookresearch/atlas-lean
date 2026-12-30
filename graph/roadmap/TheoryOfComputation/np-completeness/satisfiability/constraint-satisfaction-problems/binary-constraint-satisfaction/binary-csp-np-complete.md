# BINARY CONSTRAINT SATISFACTION is NP-complete

In [binary constraint satisfaction](binary-csp-dec.md), each variable has a
finite list of allowed natural numbers. Each constraint names two variable
indices, possibly equal, and lists the allowed ordered pairs of values.
A bitstring is accepted exactly when it decodes under the canonical encoding,
all indices are in range and an assignment chooses a listed value for each
variable while satisfying every constraint. An empty domain rules out an
assignment. With no variables and no constraints the empty assignment works.

This decision problem belongs to NP. Every decision problem in NP has a
polynomial-time many-one reduction to it: a map on bitstrings that preserves
the answer on every input, with undecodable strings and out-of-range indices
counting as no-instances of binary constraint satisfaction.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), CONSTRAINT SATISFACTION; Rina Dechter, *Constraint Processing* (2003).
