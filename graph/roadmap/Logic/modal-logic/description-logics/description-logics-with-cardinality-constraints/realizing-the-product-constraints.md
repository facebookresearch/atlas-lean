# Realizing the inverse-role product constraints for given concept extensions

Let $\Delta$ be a finite nonempty set and let $A_0, B_0, C_0 \subseteq \Delta$ with

$$
|C_0| = |A_0| \cdot |B_0| .
$$

1. If $A_0$ and $B_0$ are not empty, then there are relations $r_0, s_0 \subseteq \Delta \times \Delta$ such that the interpretation with domain $\Delta$ that interprets $A, B, C, r, s$ by $A_0, B_0, C_0, r_0, s_0$ satisfies the [inverse-role multiplication constraints](alciscc-cardinality-product-constraints.md) for $A, B, C$ with the auxiliary roles $r, s$.
2. If $A_0$ and $B_0$ are both empty, then $r_0 = s_0 = \emptyset$ has this property.
3. If exactly one of $A_0$ and $B_0$ is empty, then no relations $r_0, s_0$ have it.

So the constraints express $|C| = |A| \cdot |B|$ for positive cardinalities, but a zero factor beside a positive one is not realized.

## Depends on

- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)
- [Finite interpretations](finite-interpretation.md)

## Expansion

A good expansion first compares the statement with Example 8 in the paper of Baader, Bednarczyk and Rudolph, then gives the relation $r_0 = A_0 \times B_0$ and a relation $s_0$ that divides $C_0$ into blocks of $|B_0|$ elements, one for each element of $A_0$.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, Example 8, p. 620 (not read; unverified), for the constraints.

The main result is derived here.
