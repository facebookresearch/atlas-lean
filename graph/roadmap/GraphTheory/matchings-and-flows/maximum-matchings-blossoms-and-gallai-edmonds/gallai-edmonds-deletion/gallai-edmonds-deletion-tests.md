# The Gallai–Edmonds partition by matching-number tests

A vertex lies in $D$ exactly
when deleting it preserves the matching number. Outside $D$ deletion lowers the number by
exactly one, equivalently every maximum matching covers that vertex. The set $A$ consists of
the vertices with a drop of one that have a neighbor with no drop; $C$ consists of the rest
of the vertices with a drop of one.

## Sources

- N. Immorlica, *Matching: Edmonds–Gallai Decomposition, Edmonds' Algorithm*, [Lecture 2, proof of Theorem 0.1, Case 1, and the definitions of $D,A,C$, pp. 1–2](https://immorlica.com/combOpt/lec2.pdf#page=1). The source states the drop for a vertex covered by every maximum matching; the converse for $D$ and the deletion tests for $A$ and $C$ are not stated there and are proved here.
