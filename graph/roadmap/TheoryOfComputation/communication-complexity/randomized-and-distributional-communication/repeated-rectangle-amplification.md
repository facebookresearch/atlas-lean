# Amplifying rectangle bias by intersection

A finite Boolean communication matrix
has $Z$ zero entries and $O$ ones. Choose a rectangle (a row set times a column set) using
a uniform seed from a finite nonempty set. Suppose it keeps each zero with probability at
least $a\ge0$ and each one with probability at most $b$. For any $k$ and penalty $w>0$,
put $L=Za^k-wOb^k$. If $L\ge0$, some intersection of $k$ sample rectangles contains at
least $L$ zeros, and its ones occupy at most $1/(1+w)$ of its entries (in count form, also
for an empty rectangle).

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
