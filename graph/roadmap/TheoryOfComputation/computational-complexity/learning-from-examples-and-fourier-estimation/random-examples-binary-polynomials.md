# Uniform examples determine a binary polynomial

Let the hypothesis family comprise
all sums modulo two of squarefree monomials from a finite catalogue $F$ on $n$ binary
variables, with each monomial involving at most $d$ variables. Draw $m$ independent uniform
inputs and label them with any fixed member of the family. The probability that a different
coefficient vector is consistent with every label is at most
$(2^{|F|}-1)(1-2^{-d})^m$. Thus a consistent coefficient vector is unique except on this
event; the bound concerns sample identification and not the time to solve the equations.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercises 6.11 and 6.30(a), pp. 165 and 167, ask for the nonzero-value probability bound and high-probability identification of bounded-degree binary polynomials from random examples. The explicit failure probability for any supplied finite monomial catalogue is proved here; no learner runtime is asserted.
