# One private subdivision vertex with an idle loop

Given a directed weight matrix $A$, retain every old entry and add a new vertex with loop weight
one. The only other new arcs go from $u$ to the new vertex with weight $p$, and from it to $v$
with weight $q$. The endpoints may coincide, and the original $u$-to-$v$ arc may already exist.

## Sources

- Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, p. 178, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source splits each parallel unit arc and adds a loop on its private vertex. The two segment weights here need not be one.
