# Exact sequence of pointed sets: a sequence of basepoint-preserving maps in which, at each term, the image of the incoming map equals the preimage of the basepoint under the outgoing map

Let $\cdots \to A_{k+1} \xrightarrow{f_{k+1}} A_k \xrightarrow{f_k} A_{k-1} \to \cdots$ be a finite or infinite sequence of pointed sets $(A_k, a_k)$ and basepoint-preserving maps $f_k\colon A_k \to A_{k-1}$, so that $f_k(a_k) = a_{k-1}$. The sequence is *exact at* a term $A_k$ that has both an incoming map $f_{k+1}$ and an outgoing map $f_k$ if $f_{k+1}(A_{k+1}) = f_k^{-1}(\{a_{k-1}\})$. The sequence is *exact* if it is exact at every term that has both an incoming and an outgoing map.

## Depends on

- [Pointed sets and basepoint-preserving maps](../../../../CategoryTheory/examples-of-categories/the-category-of-sets/pointed-sets-and-point-preserving-maps/statement.md)
- [Exactness at the middle term of two consecutive pointed maps](../../../not-yet-classified/pointed-exact-sequence/exact-at.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
