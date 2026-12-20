# Solutions of exponential expressions in a direct product

Let $n\ge 1$ be an integer, let $G_1,\ldots,G_n$ be groups, and choose $t_i\in G_i$ for each $1\le i\le n$. For each $i$, let $E_i$ be a finite formal product of powers of fixed elements of $G_i$, with one variable as the exponent at each position. The same variable may occur more than once, including in different expressions. Let $X$ be the set of all variables occurring in $E_1,\ldots,E_n$. For any such expression $F$ using only variables from $X$ and any target $t$ in its group, let $S_X(F=t)$ be the set of maps $X\to\mathbb Z$ for which substitution and ordered multiplication give $t$. Variables absent from $F$ impose no constraint, and an empty product evaluates to the identity.

In the group $G=\prod_{i=1}^n G_i$ with coordinatewise multiplication, form $E$ by replacing each base in $E_i$ by the tuple with that base in coordinate $i$ and identities elsewhere, then concatenating the expressions in the order $1,\ldots,n$. Then

$$
S_X(E=(t_1,\ldots,t_n))=\bigcap_{i=1}^n S_X(E_i=t_i).
$$

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- D. König, M. Lohrey and G. Zetzsche, "Knapsack and subset sum problems in nilpotent, polycyclic, and co-context-free groups", in Algebra and Computer Science, Contemporary Mathematics 677, American Mathematical Society (2016), 129–144, doi:10.1090/conm/677/13625; arXiv:1507.05145v1, Section 6.1, Lemma 6.1, p. 10.
