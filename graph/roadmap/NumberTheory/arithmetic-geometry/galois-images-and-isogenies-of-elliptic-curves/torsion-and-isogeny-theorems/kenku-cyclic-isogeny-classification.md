# Kenku's classification of cyclic isogeny degrees over Q

An elliptic curve over $\mathbb{Q}$ admits a $\mathbb{Q}$-rational cyclic isogeny of degree $N \ge 1$ if and only if $N$ belongs to a finite explicit list of $26$ integers (with maximum $163$), and every $\mathbb{Q}$-isogeny class of elliptic curves contains at most $8$ isomorphism classes.

**Theorem (Kenku, 1982, Theorem 1 and Theorem 2 — Cyclic rational isogenies of composite degree).** Let $N \ge 1$ be a positive integer. There exists an elliptic curve $E/\mathbb{Q}$ admitting a $\mathbb{Q}$-rational cyclic isogeny of degree $N$ (equivalently, $Y_0(N)(\mathbb{Q}) \ne \emptyset$) if and only if

$$
N \in \{1, 2, 3, \dots, 19, 21, 25, 27, 37, 43, 67, 163\}.
$$

Moreover:

1. (**Infinite vs. finite families**) $Y_0(N)(\mathbb{Q})$ is infinite precisely when $X_0(N)$ has genus $0$, namely for $N \in \{1, \dots, 10, 12, 13, 16, 18, 25\}$, and finite and nonempty for the remaining $11$ values $N \in \{11, 14, 15, 17, 19, 21, 27, 37, 43, 67, 163\}$;
2. (**Bound on isogeny-class size**) Every $\mathbb{Q}$-isogeny class of elliptic curves over $\mathbb{Q}$ has at most $8$ distinct $\mathbb{Q}$-isomorphism classes (achieved, for example, by $2$-power isogeny classes containing a cyclic $16$-isogeny and by classes combining $2$- and $3$-isogenies with a cyclic $12$-isogeny).

## Expansion

Kenku completed Mazur's prime-degree theorem by determining $X_0(N)(\mathbb{Q})$ for the remaining composite levels whose prime divisors lie in Mazur's list. Required sub-nodes include:

- elimination of the remaining prime-power levels $N \in \{32, 49, 81, 121, 125, 169\}$ (as summarized in Kenku 1982, Theorem 1);
- elimination of all remaining composite levels outside the list above via explicit models and descent on the modular curves $X_0(N)$ and their Atkin–Lehner quotients $X_0^+(N)$ (as summarized in Kenku 1982, Theorem 1);
- deduction of the sharp bound $\le 8$ on the size of a $\mathbb{Q}$-isogeny class from the allowed prime-power degrees (Kenku 1982, Theorem 2).

## Depends on

- [Mazur's rational isogeny theorem](mazur-isogeny-theorem.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Proof depends on

- [Mazur's rational isogeny theorem](mazur-isogeny-theorem.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](../mod-l-and-l-adic-classification/modular-curves-for-open-subgroups.md)

## Sources

- Monsur A. Kenku, *On the number of $\mathbb{Q}$-isomorphism classes of elliptic curves in each $\mathbb{Q}$-isogeny class*, Journal of Number Theory 15 (1982), no. 2, 199–202, Theorem 1 and Theorem 2, <https://doi.org/10.1016/0022-314X(82)90025-7>.
