# Peiffer equivalence of identity sequences

Fix a presentation $\langle X\mid R\rangle$. For a term $A=(w,r,e)$ of an identity sequence,
write $c(A)=wr^e w^{-1}$ for its associated word and $A^*=(w,r,-e)$ for its formal inverse.
For a word $u$ on $X^{\pm1}$ put $u\cdot A=(uw,r,e)$, with $uw$ denoting concatenation.

**Peiffer equivalence** is the smallest equivalence relation on identity sequences containing
the following changes, with the rest of the list fixed:

- Replace $w$ in a term by a word representing the same element of $F(X)$.
- Insert or delete an adjacent pair $(A,A^*)$ at any position.
- Replace an adjacent pair $(A,B)$ by either of the pairs

    $$
    (B,c(B)^{-1}\cdot A)\qquad\text{or}\qquad(c(A)\cdot B,A).
    $$

## Depends on

- [Identity sequences of formal relator conjugates](identity-sequences-of-formal-relator-conjugates.md)
- [Free group](../../../free-groups/free-group.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None. This is a definition.

## Expansion

Check §1.2 for formal cancellation and the conjugating word in each direction of the exchange.

## Sources

- G. Baumslag, M. R. Bridson, C. F. Miller III and H. Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), §1.2, p. 460, DOI 10.1007/s000140050136.
