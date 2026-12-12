# Surányi reduction form

Let $K$ be the first-order predicate calculus. The page assumes that $K$ has predicate letters of every arity and no equality, function symbols or individual constants, that its formulas are built from atomic formulas $R(u_1, \dots, u_n)$, with $R$ a predicate letter of arity $n$ and $u_1, \dots, u_n$ individual variables, by $\neg$, $\vee$ and the existential quantifier, that the other connectives abbreviate formulas in $\neg$ and $\vee$, and that the universal quantifier $(z)$ abbreviates $\neg(\exists z)\neg$. A formula of $K$ is in *Surányi reduction form* if it is

$$
(\exists x)(\exists y)(\exists z) M_1 \vee (\exists x)(\exists y)(z) M_2,
$$

where $M_1$ and $M_2$ are quantifier-free and contain only monadic and dyadic predicate letters. The page assumes that $M_1$ and $M_2$ contain no individual variables other than $x$, $y$ and $z$.

## Remarks

The source states: "THEOREM. For every wff $\mathfrak{A}$ in $K$, we can construct a wff $\mathfrak{B}$ of the following form: (I) $(\exists x)(\exists y)(\exists z) M_1 \vee (\exists x)(\exists y)(z) M_2$ where $M_1$ and $M_2$ are quantifier-free and contain non but monadic and duadic predicates. And, in this case, $\mathfrak{A}$ is equivalent to $\mathfrak{B}$ in regard to the universal validity." and "From now on, we shall denote Surányi Reduction Form (I) of an arbitrary wff $\mathfrak{A}$ in $K$ as $\mathfrak{A}^*$." (p. 147). Its proof of Theorem 2 states: "Let us notice that $\widetilde{\mathfrak{A}}^*$ is of a form $\exists_x\exists_y\exists_z \widetilde{M}_1^* \vee \exists_x\exists_y \neg\exists_z\neg \widetilde{M}_2^*$ where $\widetilde{M}_1^*$ and $\widetilde{M}_2^*$ correspond to $M_1$ and $M_2$ respectively." (p. 151).

The page adds the description of the language of $K$, which the source does not give, the reading of $(z)$ as $\neg(\exists z)\neg$, which the source's proof of Theorem 2 uses, and the restriction of $M_1$ and $M_2$ to the variables $x$, $y$ and $z$, the only ones for which the source defines its translation into $L$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Nakamura, "On a propositional calculus whose decision problem is recursively unsolvable", *Nagoya Mathematical Journal* 38, 1970, pp. 145–152, [doi:10.1017/S0027763000013593](https://doi.org/10.1017/S0027763000013593); read in the published version, as page images of the open-access copy on Cambridge Core: §2, p. 147, and §3, p. 151.
