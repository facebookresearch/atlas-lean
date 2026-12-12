# $A_\infty$-functors and quasi-equivalences

An $A_\infty$-functor between $A_\infty$-categories consists of an object map and a hierarchy of multilinear maps $\mathcal F^d$ of degree $1 - d$ intertwining the $A_\infty$-operations; it is a quasi-equivalence when it induces an equivalence on cohomology categories, and over a field every quasi-equivalence admits a homotopy inverse.

Let $\mathcal A$ and $\mathcal B$ be $A_\infty$-categories over a commutative ring $R$.

1. **$A_\infty$-functor:** An **$A_\infty$-functor** $\mathcal F : \mathcal A \to \mathcal B$ consists of a map $\mathcal F : \operatorname{Ob}(\mathcal A) \to \operatorname{Ob}(\mathcal B)$ and, for every integer $d \ge 1$ and objects $X_0, \dots, X_d \in \operatorname{Ob}(\mathcal A)$, an $R$-multilinear map of degree $1 - d$,

$$
\mathcal F^d : \hom_{\mathcal A}(X_{d-1}, X_d) \otimes_R \cdots \otimes_R \hom_{\mathcal A}(X_0, X_1) \to \hom_{\mathcal B}(\mathcal F X_0, \mathcal F X_d)[1 - d],
$$

satisfying for every $d \ge 1$ and composable homogeneous morphisms $a_1, \dots, a_d$ the $A_\infty$-functor equations:

$$
\sum_{r=1}^{d} \sum_{s_1 + \cdots + s_r = d} \mu^r_{\mathcal B}\bigl(\mathcal F^{s_r}(a_d, \dots, a_{d-s_r+1}), \dots, \mathcal F^{s_1}(a_{s_1}, \dots, a_1)\bigr) = \sum_{m=1}^{d} \sum_{n=0}^{d-m} (-1)^{\maltese_n} \mathcal F^{d-m+1}\bigl(a_d, \dots, \mu^m_{\mathcal A}(a_{n+m}, \dots, a_{n+1}), \dots, a_1\bigr),
$$

where the inner left-hand sum runs over positive integers $s_1, \dots, s_r \ge 1$ with $s_1 + \cdots + s_r = d$. For $d = 1$, $\mathcal F^1$ is a cochain map; for $d = 2$, $\mathcal F^1$ preserves $\mu^2$ up to the homotopy $\mathcal F^2$, so $H(\mathcal F) : H(\mathcal A) \to H(\mathcal B)$ is a graded functor when $\mathcal F$ is cohomologically unital.

2. **Composition and quasi-equivalences:** $A_\infty$-functors compose strictly via $(\mathcal G \circ \mathcal F)^d = \sum_{r \ge 1} \sum_{s_1 + \cdots + s_r = d} \mathcal G^r(\mathcal F^{s_r} \otimes \cdots \otimes \mathcal F^{s_1})$. A cohomologically unital $A_\infty$-functor $\mathcal F : \mathcal A \to \mathcal B$ is a **quasi-isomorphism** (for $A_\infty$-algebras or when $\mathcal F$ is bijective on objects) if each $\mathcal F^1$ induces an isomorphism on cohomology, and a **quasi-equivalence** if $H(\mathcal F) : H(\mathcal A) \to H(\mathcal B)$ is an equivalence of graded categories (cohomologically full, faithful, and essentially surjective on $H^0$). Over a field $\mathbb K$, every cohomologically unital quasi-equivalence admits a cohomologically unital $A_\infty$-functor $\mathcal G : \mathcal B \to \mathcal A$ that is inverse to $\mathcal F$ up to natural isomorphism in $H^0(\operatorname{fun}(\mathcal A, \mathcal A))$ and $H^0(\operatorname{fun}(\mathcal B, \mathcal B))$.

## Depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](a-infinity-bar-construction-and-coderivations.md)

## Proof depends on

- [$A_\infty$-categories and the cohomological category](a-infinity-category-and-cohomological-category.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](a-infinity-bar-construction-and-coderivations.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1b and §1h (Theorem 1.13, Whitehead theorem for $A_\infty$-functors), [doi:10.4171/063](https://doi.org/10.4171/063).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §3.4 and §3.7, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
