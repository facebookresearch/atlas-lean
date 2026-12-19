# Base change and coefficient descent for geometric cusp forms

Let $k,N\ge1$ be integers, let $K$ be a field of characteristic zero and write $S_K$ for the geometric weight-$k$ cusp forms on $\Gamma_1(N)$ over $K$. Extension of scalars gives an isomorphism

$$
K\otimes_{\mathbb Q} S_{\mathbb Q}\longrightarrow S_K,\qquad a\otimes f\longmapsto a f_K,
$$

where $f_K$ denotes the law after base change. For every subfield $K'\subseteq K$, a form $f\in S_K$ comes from $S_{K'}$ if and only if every coefficient of $f_\infty(q)$ lies in $K'$. Here $f_\infty(q)$ is the formal expansion on the Tate curve with its natural roots-of-unity level structure, measured in the tensor power $(dt/t)^{\otimes k}$ of the invariant differential in the multiplicative coordinate $t$.

## Depends on

- [Cuspidality for geometric forms of level Γ₁(N)](cuspidality-for-geometric-forms-of-level-gamma-one.md)
- The normalized evaluation $f_\infty(q)$ of §2.5: use the Tate curve with its natural $\mu_N$-level embedding and the trivialization $(dt/t)^{\otimes k}$.

## Proof depends on

- Base change for global sections of the cusp sheaf in characteristic zero.
- Injectivity of normalized Tate evaluation over the algebraically closed ambient field and compatibility with change of scalars.
- Scalar descent for the form fixed by the automorphisms over the coefficient subfield.

## Expansion

- Realize the cusp forms as global sections of the appropriate invertible sheaf on the modular stack over $\mathbb Q$ and establish base change for these sections.
- Reduce the descent criterion to an algebraically closed ambient field, prove that the expansion determines the form and compare the expansions under all automorphisms fixing the smaller field.

## Sources

- P. Deligne and J.-P. Serre, [*Formes modulaires de poids 1*](https://www.numdam.org/item/ASENS_1974_4_7_4_507_0.pdf#page=7), Annales scientifiques de l’École Normale Supérieure (4) 7 (1974), §2.5, p. 511, for the formal expansion; §2.6, p. 512, formula (2.6.1) for base change and the following paragraph for the subfield criterion.
- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in Mathematics 349 (1973), VII, 3.2 (not read; unverified), as cited in Deligne–Serre §2.6.
