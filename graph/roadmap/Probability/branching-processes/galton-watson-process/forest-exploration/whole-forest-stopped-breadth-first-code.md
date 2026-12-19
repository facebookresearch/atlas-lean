# Stopped breadth-first code of an ordered Galton–Watson forest

Let $k\ge1$ and let $F$ be an ordered forest of $k$ independent Galton–Watson trees with common offspring distribution $\nu$ on $\mathbb N$, with $\nu(\{1\})<1$. Visit all roots from left to right before visiting their children. Write $N$ for the number of vertices, possibly infinite, and let $B$ be the integer code in the resulting whole-forest breadth-first order: $B_0=0$ and each step is the visited vertex's offspring number minus one.

Let $X_1,X_2,\ldots$ be independent with law $\nu$, put $W_0=0$ and $W_n=\sum_{i=1}^n(X_i-1)$, and let $\sigma=\inf\{n\ge1:W_n=-k\}$, with $\inf\varnothing=\infty$. The recorded code $(B_n)_{0\le n\le N}$ has the same law as $(W_n)_{0\le n\le\sigma}$, with the length included in the law. In the infinite case the entire infinite sequence is recorded. The result is not conditional on extinction and makes no claim about a specific continuation after the stopping time.

## Depends on

- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)
- [First passage of the exploration walk](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md)

## Proof depends on

- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Expansion

Link the whole-forest breadth-first coding, its stopping rule as the first hit of $-k$, and the branching-property argument identifying the increment law of the concatenated code. Tree-by-tree breadth-first enumeration is not the enumeration used in this theorem.

## Sources

- L. Chaumont, [“Breadth First Search Coding of Multitype Forests with Application to Lamperti Representation”](https://doi.org/10.1007/978-3-319-18585-9_24), *Séminaire de Probabilités XLVII*, Lecture Notes in Mathematics, Springer, 2015, pp. 561–584; [author’s chapter, §3.1, pp. 7–8](https://chaumont.pages.math.cnrs.fr/rpdfiles/ch7.pdf#page=7), (2), (10)–(11), Theorem 4, and [§3.4, Theorem 5(1)–(2) and its proof, pp. 14–15](https://chaumont.pages.math.cnrs.fr/rpdfiles/ch7.pdf#page=14), in the single-type discrete case.
