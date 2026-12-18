# Quadratic integer systems encode as equations in free class-two nilpotent groups

Let $q\ge 2$ and $m,n\ge 1$ be integers. Let $G=N(2,q)$ be the free group on $a_1,\ldots,a_q$ in the variety of groups whose commutators commute with every element. Set $a=a_1$, $b=a_2$, and $[u,v]=uvu^{-1}v^{-1}$. For integer coefficients $\alpha_i,\beta_{ij},\gamma_{ijk}$ indexed by $1\le i\le m$ and $1\le j,k\le n$, the system $\alpha_i+\sum_{j=1}^{n}\beta_{ij}x_j+\sum_{j,k=1}^{n}\gamma_{ijk}x_jx_k=0$ for $1\le i\le m$ has a solution in integers if and only if the following system has a solution in the $2n$ group variables $y_1,\ldots,y_n,z_1,\ldots,z_n$: impose $[a,y_j]=1$, $[b,z_j]=1$, and $[b,y_j]=[z_j,a]$ for each $1\le j\le n$, and for each $1\le i\le m$ impose

$$
[a,b]^{\alpha_i}\prod_{j=1}^{n}[a,z_j]^{\beta_{ij}}\prod_{j,k=1}^{n}[y_j,z_k]^{\gamma_{ijk}}=1.
$$

The factors in each product commute, so the product order does not matter. The source writes $3q$ additional equations indexed by $1\le j\le q$; both counts use the number $n$ of integer unknowns, not the group rank $q$.

## Depends on

- [Group](../../group-basics/group.md)
- [Free group of a variety on a finite set](../automorphisms-of-categories-of-relatively-free-g/relatively-free-group.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [Three commutator equations force a common exponent](class-two-paired-exponents.md)

## Sources

- M. Duchin, H. Liang and M. Shapiro, "Equations in nilpotent groups", Proceedings of the American Mathematical Society 143 (2015), 4723–4731, doi:10.1090/proc/12630; arXiv:1401.2471v1, §2, proof of Theorem 4, pp. 5–6.
