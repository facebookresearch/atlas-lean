# Admissible and Member relations

Let $\mathbb{N}$ be the natural numbers. For $\mathbf{X}=(X_1,X_2)$ and $\mathbf{Y}=(Y_1,Y_2)$ in $\mathbb{N}^2$ put $g(\mathbf{X},\mathbf{Y})=\bigl|\sin X_2-\sin X_1-|\sin Y_2-\sin Y_1|\bigr|$, and let $\mathbf{Best}$ be the relation on $\mathbb{N}\times\mathbb{N}\times\mathbb{N}^2\times\mathbb{N}$ that holds for $(d,e,\mathbf{X},Y_1)$ exactly when there is $Y_2\in\mathbb{N}$ with $Y_1\le d$, $Y_2\le e$, $Y_1<Y_2$ and $g(\mathbf{X},\mathbf{Y})<g(\mathbf{X},\mathbf{Z})$ for every $\mathbf{Z}=(Z_1,Z_2)$ with $Z_1\le d$, $Z_2\le e$ and $\{Z_1,Z_2\}\ne\{Y_1,Y_2\}$, where $\mathbf{Y}=(Y_1,Y_2)$. Define $\mathrm{Admissible}$ to be the $12$-ary relation on $\mathbb{N}$ that holds precisely for tuples $(d_1, d_2, d_3, d_4, e_1, e_2, X_1, X_2, X_3, X_4, s, t) \in \mathbb{N}^{12}$ such that:

- $d_1 < d_2 < d_3$ are consecutive [best approximates](best-approximate.md) of $X_1$,
- $d_1 \le d_4 < d_2$ and $d_4$ is a [best approximate](best-approximate.md) of $X_3$,
- $d_1 \le e_1 < d_2 \le e_2 < d_3$ and $e_1, e_2$ are [best approximates](best-approximate.md) of $X_2$,
- for each $i=1,2$ there is a natural number $Y_i\le d_i$ with $\sin Y_i\le\sin X_4$ such that $\sin j\le\sin Y_i$ whenever $j\le d_i$ and $\sin j\le\sin X_4$,
- $\mathbf{Best}(d_1,e_1,Y_1,X_4,s)$ and $\mathbf{Best}(d_2,e_2,Y_2,X_4,t)$ hold for those witnesses.

Thus $Y_i=X_4|_{d_i}$ is the best approximate up to $d_i$. If either maximum is absent, $\mathrm{Admissible}$ is false. Define $\mathrm{Member}$ to be the $6$-ary relation on $\mathbb{N}$ with $\mathrm{Member}(X_1, X_2, X_3, X_4, s, t)$ holding precisely when there exist $d_1, d_2, d_3, d_4, e_1, e_2 \in \mathbb{N}$ such that $\mathrm{Admissible}(d_1, d_2, d_3, d_4, e_1, e_2, X_1, X_2, X_3, X_4, s, t)$.

## Depends on

- [Best approximates via sine](best-approximate.md)

## Proof depends on

None.

## Sources

- E. Blanchard and P. Hieronymi, "Decidability bounds for Presburger arithmetic extended by sine", *Annals of Pure and Applied Logic* 175(10), 2024, article 103487, doi:[10.1016/j.apal.2024.103487](https://doi.org/10.1016/j.apal.2024.103487); read as arXiv:2204.00099v2 ([arXiv](https://arxiv.org/abs/2204.00099v2)), whose numbering is used: Definition 3.17.
