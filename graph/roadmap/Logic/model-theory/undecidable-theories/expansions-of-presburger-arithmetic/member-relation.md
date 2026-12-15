# Admissible and Member relations

Let $\mathbb{N}$ be the natural numbers and let $\mathbf{Best}$ denote the Best relation. Define $\mathrm{Admissible}$ to be the $12$-ary relation on $\mathbb{N}$ that holds precisely for tuples $(d_1, d_2, d_3, d_4, e_1, e_2, X_1, X_2, X_3, X_4, s, t) \in \mathbb{N}^{12}$ such that:

- $d_1 < d_2 < d_3$ are consecutive [best approximates](best-approximate.md) of $X_1$,
- $d_1 \le d_4 < d_2$ and $d_4$ is a [best approximate](best-approximate.md) of $X_3$,
- $d_1 \le e_1 < d_2 \le e_2 < d_3$ and $e_1, e_2$ are [best approximates](best-approximate.md) of $X_2$,
- $\mathbf{Best}(d_1, e_1, X_4|_{d_1}, X_4, s)$,
- $\mathbf{Best}(d_2, e_2, X_4|_{d_2}, X_4, t)$,

where $X|_d$ denotes the best approximate of $X$ up to $d$. Define $\mathrm{Member}$ to be the $6$-ary relation on $\mathbb{N}$ with $\mathrm{Member}(X_1, X_2, X_3, X_4, s, t)$ holding precisely when there exist $d_1, d_2, d_3, d_4, e_1, e_2 \in \mathbb{N}$ such that $\mathrm{Admissible}(d_1, d_2, d_3, d_4, e_1, e_2, X_1, X_2, X_3, X_4, s, t)$.

## Depends on

- [Best approximates via sine](best-approximate.md)

## Proof depends on

None.

## Expansion

- Define the relation $\mathbf{Best}$ on $\mathbb{N} \times \mathbb{N} \times \mathbb{N}^2 \times \mathbb{N}$ (Blanchard and Hieronymi, Definition 3.9).

## Sources

- E. Blanchard and P. Hieronymi, "Decidability bounds for Presburger arithmetic extended by sine", *Annals of Pure and Applied Logic* 175(10), 2024, article 103487, doi:[10.1016/j.apal.2024.103487](https://doi.org/10.1016/j.apal.2024.103487); read as arXiv:2204.00099v2 ([arXiv](https://arxiv.org/abs/2204.00099v2)), whose numbering is used: Definition 3.17.
