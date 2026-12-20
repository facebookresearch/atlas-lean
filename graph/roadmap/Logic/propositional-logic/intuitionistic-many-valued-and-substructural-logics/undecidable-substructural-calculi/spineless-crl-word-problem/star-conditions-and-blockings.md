# Exponential power conditions, matrix blockings, and blocking solutions

Let $[D] : x_1 \cdots x_n \leq \bigvee_{d \in D} x_1^{d(1)} \cdots x_n^{d(n)}$ be an $n$-variable [simple equation](../simple-and-spineless-equations-over.md), where $D \subseteq \mathbb{N}^n$ is finite and nonempty with no index $i \in \{1, \dots, n\}$ satisfying $d(i) = 0$ for all $d \in D$.

**Additive vector notation.** Let $\mathbb{F} := \{f \in \mathbb{N}^{\mathbb{Z}^+} : |\mathrm{supp}(f)| < \infty\}$ be the free commutative monoid of finitely supported sequences of natural numbers, where $\mathrm{supp}(f) := \{i \in \mathbb{Z}^+ : f(i) \neq 0\}$ and $\mathbf{0}$ is the constantly zero sequence. For $S \subseteq \mathbb{Z}^+$, identify $\mathbb{F}_S := \{f \in \mathbb{F} : \mathrm{supp}(f) \subseteq S\}$ with column vectors supported on $S$, and write $\mathbb{F}_n := \mathbb{F}_{\{1, \dots, n\}}$ and $\mathbf{1}_n \in \mathbb{F}_n$ for the vector equal to $1$ on $\{1, \dots, n\}$ and $0$ elsewhere. Write $\mathbb{F}^\top$ and $\mathbb{F}_n^\top$ for the corresponding sets of row vectors; for $\sigma \in \mathbb{F}^\top$ and $f \in \mathbb{F}$, their dot product is $\sigma f := \sum_{i \geq 1} \sigma(i) f(i) \in \mathbb{N}$, and for $X \subseteq \mathbb{F}$, $\sigma X := \{\sigma f : f \in X\}$ and $\mathrm{supp}(X) := \bigcup_{f \in X} \mathrm{supp}(f)$. A $k$-variable monoidal substitution $\boldsymbol{\sigma} : \mathbb{F}_n \to \mathbb{F}_k$ is represented by a $k \times n$ matrix over $\mathbb{N}$ whose rows are $\sigma_1, \dots, \sigma_k \in \mathbb{F}_n^\top$. For a finite set $D \subseteq \mathbb{F}_n$, define

$$
\Delta D := \sum_{i=1}^n \max\{|d(i) - d'(i)| : d, d' \in D\}.
$$

**Conditions $(\star S)$, $(\star K)$, and $(\star\star K)$.** For a subset $S \subseteq \mathbb{N}$, the simple equation $[D]$ satisfies $(\star S)$ if for all $\sigma \in \mathbb{F}_n^\top$ and $C \in \mathbb{N}$,

$$
\bigl(\forall d \in D,\; C + \sigma d \in S\bigr) \implies \exists \bar{d} \in D,\; \sigma \bar{d} = \sigma \mathbf{1}_n.
$$

For an integer $K > 1$, let $K^{\mathbb{N}} := \{K^m : m \in \mathbb{N}\}$. Say that $[D]$ satisfies $(\star K)$ when it satisfies $(\star K^{\mathbb{N}})$, and satisfies $(\star)$ when $(\star K)$ holds for some $K > 1$. Say that $[D]$ satisfies $(\star\star K)$ if for all $\sigma, \sigma' \in \mathbb{F}_n^\top$ and all $C, C' \in \mathbb{N}$,

$$
\bigl(\forall d \in D,\; C + \sigma d \in K^{\mathbb{N}} \text{ and } C' + \sigma' d \in K^{\mathbb{N}}\bigr) \implies \exists \bar{d} \in D,\; \sigma \bar{d} = \sigma \mathbf{1}_n \text{ and } \sigma' \bar{d} = \sigma' \mathbf{1}_n,
$$

and that $[D]$ satisfies $(\star\star)$ when $(\star\star K)$ holds for some $K > 1$.

**Blockings.** Let $D \subseteq \mathbb{F}_n$ be a finite nonempty set with $\mathrm{supp}(D) = \{1, \dots, n\}$. A *blocking* of $D$ of size $k \geq 1$ consists of an ordered partition $\mathfrak{b} = (R_0, R_1, \dots, R_k)$ of $\{1, \dots, n\}$ (with $R_0$ possibly empty and $R_1, \dots, R_k$ nonempty) and an ordered partition $(D_0^{\mathfrak{b}}, D_1^{\mathfrak{b}}, \dots, D_k^{\mathfrak{b}})$ of $D$ (with $D_0^{\mathfrak{b}}$ possibly empty and $D_1^{\mathfrak{b}}, \dots, D_k^{\mathfrak{b}}$ nonempty) such that:

1. for all $i > j$ ($0 \leq j < i \leq k$), every $d \in D_j^{\mathfrak{b}}$ satisfies $d(r) = 0$ for all $r \in R_i$ (all blocks strictly below the diagonal are zero), and
2. for every $1 \leq j \leq k$, every row $r \in R_j$ has $d(r) \neq 0$ for some $d \in D_j^{\mathfrak{b}}$, and every column $d \in D_j^{\mathfrak{b}}$ has $d(r) \neq 0$ for some $r \in R_j$ (no row or column of any positive diagonal block is all zero).

Either partition uniquely determines the other: $D_j^{\mathfrak{b}} = \{d \in D : \mathrm{supp}(d) \cap R_j \neq \emptyset\} \setminus (D_{j+1}^{\mathfrak{b}} \cup \dots \cup D_k^{\mathfrak{b}})$ for $1 \leq j \leq k$ and $D_0^{\mathfrak{b}} = D \setminus (D_1^{\mathfrak{b}} \cup \dots \cup D_k^{\mathfrak{b}})$; symmetrically, $R_i = \{r \in \{1, \dots, n\} : (\forall \ell < i,\; \forall d \in D_\ell^{\mathfrak{b}},\; d(r) = 0) \text{ and } (\exists d \in D_i^{\mathfrak{b}},\; d(r) \neq 0)\}$ for $1 \leq i \leq k$. A $1$-variable substitution $\sigma \in \mathbb{F}_n^\top$ *induces* a blocking $\mathfrak{b}$ on $D$ if the column partition $(D_0, D_1, \dots, D_k)$ ($k \geq 1$) determined by $D_0 = \{d \in D : \sigma d = 0\}$ and $0 < \sigma D_1 < \dots < \sigma D_k$ (each $\sigma D_j$ a singleton for $j \geq 1$) equals $(D_0^{\mathfrak{b}}, \dots, D_k^{\mathfrak{b}})$.

**Positivity and blocking solutions.** For $T \subseteq S \subseteq \mathbb{Z}^+$, a vector $f \in \mathbb{F}$ (or $\sigma \in \mathbb{F}^\top$) is *$T$-positive* if $f(r) > 0$ for some $r \in T$, and *$(T, S)$-positive* if it is $T$-positive and $\mathrm{supp}(f) \subseteq S$. A substitution $\sigma \in \mathbb{F}_n^\top$ (or $\boldsymbol{\sigma} : \mathbb{F}_n \to \mathbb{F}_k$) is a *solution* for a subset $A \subseteq \mathbb{F}_n$ if $\sigma A$ (respectively $\boldsymbol{\sigma} A$) has cardinality at most $1$. Given a blocking $\mathfrak{b} = (R_0, R_1, \dots, R_k)$ of $D$, set $R_i^+ := R_i \cup \dots \cup R_k$. A row vector $\sigma \in \mathbb{F}_n^\top$ is a *$(\mathfrak{b}, i)$-solution* for $D$ ($1 \leq i \leq k$) if $\sigma$ is $(R_i, R_i^+)$-positive and is a solution for $D_j^{\mathfrak{b}}$ for every $0 \leq j \leq k$. A $k$-variable substitution $\boldsymbol{\sigma}$ with rows $\sigma_1, \dots, \sigma_k$ is a *$\mathfrak{b}$-solution* for $D$ if $\sigma_i$ is a $(\mathfrak{b}, i)$-solution for $D$ for every $1 \leq i \leq k$.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 5.1, Section 7.4, and Sections 8.1–8.4 of arXiv:2005.00645v1.
