# Nakamura's translation of Surányi reduction forms into L

Let $K$ be the first-order predicate calculus, with its formulas in [Surányi reduction form](suranyi-reduction-form.md). The page assumes that the propositional variables of [Nakamura's system L](system-l.md) include a variable $F$ for each monadic predicate letter $F$ of $K$ and two variables $G^1$ and $G^2$ for each dyadic predicate letter $G$, all distinct. Write $U_x = X$, $U_y = Y$ and $U_z = Z$. For the subformulas $\mathfrak{S}$ of a formula in Surányi reduction form, the formula $h(\mathfrak{S})$ of $L$ is defined by induction, for $u, v \in \{x, y, z\}$:

- $h(F(u)) = \Diamond\, U_u F$ for a monadic predicate letter $F$;
- $h(G(u, v)) = \Diamond (U_u G^1 \wedge U_v G^2)$ for a dyadic predicate letter $G$;
- $h(\neg \mathfrak{S}_1) = \neg h(\mathfrak{S}_1)$, $h(\mathfrak{S}_1 \vee \mathfrak{S}_2) = h(\mathfrak{S}_1) \vee h(\mathfrak{S}_2)$ and $h((\exists u)\mathfrak{S}_1) = \exists_u h(\mathfrak{S}_1)$.

## Remarks

The source (p. 147).

The page adds the choice of distinct variables $F$, $G^1$ and $G^2$ of $L$ for the predicate letters; the source writes them with the letters' names.

## Depends on

- [Nakamura's infinitely many-valued system L](system-l.md)
- [Surányi reduction form](suranyi-reduction-form.md)

## Proof depends on

None.

## Sources

- A. Nakamura, "On a propositional calculus whose decision problem is recursively unsolvable", *Nagoya Mathematical Journal* 38, 1970, pp. 145–152, [doi:10.1017/S0027763000013593](https://doi.org/10.1017/S0027763000013593); read in the published version, as page images of the open-access copy on Cambridge Core: §2, p. 147.
