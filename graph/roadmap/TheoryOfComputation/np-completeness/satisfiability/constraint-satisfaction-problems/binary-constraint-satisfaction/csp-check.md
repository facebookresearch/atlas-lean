# The BINARY CONSTRAINT SATISFACTION check

The check accepts bit strings $x$ and $w$
exactly when $x$ decodes, under the canonical bitstring encoding, to a binary CSP instance with
domain list $(D_0, \dots, D_{n-1})$ and constraint list $C$; $w$ decodes, under the canonical
encoding of lists of natural numbers, to a list $(a_0, \dots, a_{m-1})$ with $m = n$ and
$a_d \in D_d$ for every $d < n$; and every constraint $(j, k, P) \in C$ has $j < n$, $k < n$
and $(a_j, a_k) \in P$.
