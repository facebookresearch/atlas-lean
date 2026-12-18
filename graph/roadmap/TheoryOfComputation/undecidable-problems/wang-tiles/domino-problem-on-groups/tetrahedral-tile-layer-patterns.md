# Count, instruction, value, and carry patterns for tetrahedral tiles

Let $I,A,B$ be finite nonempty sets. Give each vertex a color in $C=\{1,2\}\times I^3\times A\times B^2$, with fields for the count, instruction, value, and carry. In the ordered tetrahedral positions, let $D\subseteq C^4$ consist of the quadruples passing all four tests:

- The count tuple is one of $(1,1,2,1)$, $(2,1,1,1)$, or $(1,2,1,2)$.
- The instruction tuple is $((w,x,z),(x,y,w),(w,y,z),(x,y,z))$ for some $w,x,y,z\in I$.
- The value tuple is $(\ell,m,n,m)$ for some $\ell,m,n\in A$.
- The carry tuple is $((q,r),(q,s),(r,s),(s,q))$ for some $q,r,s\in B$.

The layer tileset contains the tuples in $D$ and their switched orientations: for each $(c_1,c_2,c_3,c_4)\in D$, include $(c_3,c_4,c_1,c_2)$. The switch acts on the whole color tuple, not on each field independently.

## Depends on

- [Tetrahedral tilings of the lamplighter group](lamplighter-tetrahedral-tilings.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Section 4.3, pp. 14–15, Figure 2 and equation (3).
