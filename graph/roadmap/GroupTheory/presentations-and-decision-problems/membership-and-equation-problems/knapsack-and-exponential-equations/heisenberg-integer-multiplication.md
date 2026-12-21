# Encoding integer multiplication by Heisenberg powers

Let $H_3(\mathbb Z)$ be the group of upper triangular $3\times 3$ integer matrices with diagonal entries $1$, under matrix multiplication. Write $I_3$ for the identity matrix and $e_{ij}$ for the matrix with a single $1$ at $(i,j)$ and zeros elsewhere. Set $A=I_3+e_{12}$, $B=I_3+e_{23}$, and $C=I_3+e_{13}$. For any integers $u,v,w$,

$$
B^u A^v (B^{-1})^u (A^{-1})^v C^w=I_3 \quad\Longleftrightarrow\quad uv=w.
$$

The integers $u,v,w$ need not be distinct.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- D. König, M. Lohrey and G. Zetzsche, "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups", in Algebra and Computer Science, Contemporary Mathematics 677, American Mathematical Society (2016), 129–144, doi:10.1090/conm/677/13625; arXiv:1507.05145v1, Section 6.1, proof of Proposition 6.2, Case 1, p. 11.
