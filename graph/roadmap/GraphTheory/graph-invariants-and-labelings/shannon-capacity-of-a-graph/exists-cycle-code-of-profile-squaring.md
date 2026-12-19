# Cycle codes from repeated squaring of a certified profile

Split the base code into
core words and one selected endpoint of each labelled pair. The core is independent and separated
from every endpoint, each fixed-label endpoint family and the selected family are independent, and
the auxiliary code is independent. Neutral auxiliary words meet neither endpoint family; each
other auxiliary word can meet only endpoints of its label. If $p$ records the resulting
code, pair, auxiliary and neutral counts, then $k$ squarings yield an independent code of
length $2^k n$ with the code count of the iterated profile.

## Sources

- Buys, Polak and Zuiddam, *Lean-verified lower bounds for the Shannon capacity of odd cycles*, [arXiv:2607.29681v1, §2, Theorem 1, pp. 1–2](https://arxiv.org/pdf/2607.29681v1#page=1), for products of valid tuples, a theorem they attribute to Gao. The indexed sufficient conditions, which do not require a nonselected endpoint to be confusable with its own parent, are not stated there and are proved here.
