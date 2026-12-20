# Polynomial evaluation of the complete implicit description

Suppose the directory computes the size bits and all matrix bits in the specified work window.
The algorithm needs neither the value of SIZE nor a ranking as input. On acyclic descriptions
it accepts iff a solution to the gate equations makes some marked output true. The count
includes the extra size queries as well as matrix construction and evaluation. All factors are
polynomial in $n,m,s,q,w+1,2^{w+1}$; hence a logspace work bound and polynomial gate count
with polynomially bounded supplied size width suffice in this model.

## Sources

- Arora–Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The binary SIZE field is implemented here; no conversion to canonical gate-list CVP or canonical TM class equality is claimed.
