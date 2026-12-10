# Space Uniform Circuit Family

Gate-query uniformity in space `O(s(n))`. One finite-state binary
multi-tape machine computes the gate count from `1^n`; another computes the
`acGateToPair` code of gate `j` from the canonical encoding of `(1^n, j)`.
For a mod gate the code is `(5, [])`, regardless of its modulus or references.
Both halt on the indicated queries. Space is measured in the original `n`,
including for gate queries, and excludes the input and output tapes.
