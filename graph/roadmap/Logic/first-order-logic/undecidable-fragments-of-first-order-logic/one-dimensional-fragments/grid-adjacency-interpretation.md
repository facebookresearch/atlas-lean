# Horizontal and vertical adjacency in a grid encoding

Let $\mathcal A$ be a structure with nonempty domain $A$, a ternary relation $R\subseteq A^3$, and a unary relation $E\subseteq A$. Define $\mathcal A^*=(A,H,V)$ as follows. For $a,b\in A$, put $(a,b)$ in $H$ exactly when there is a $c\in A$ with $R(a,b,c)$ or $R(c,a,b)$ and either both or neither of $a,b$ belong to $E$. Put $(a,b)$ in $V$ exactly when there is a $c\in A$ with $R(a,b,c)$ or $R(c,a,b)$ and exactly one of $a,b$ belongs to $E$. There is no distinctness requirement on $a,b,c$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Kieroński and A. Kuusisto, "Complexity and Expressivity of Uniform One-Dimensional Fragment with Equality", Mathematical Foundations of Computer Science 2014 (MFCS 2014), Part I, LNCS 8634 (2014), doi:10.1007/978-3-662-44522-8_31; arXiv:1409.0731v1, Section 5, p. 15, definitions of the two adjacency formulas and the interpreted structure.
