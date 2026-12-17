# Concatenated breadth-first forest codes have independent increments

Fix an integer $k\ge 1$ and a probability law $\nu$ on $\{0,1,2,\ldots\}$ with $\nu(\{1\})<1$. Let $F_1,F_2,\ldots$ be independent ordered forests, each consisting of $k$ independent Galton–Watson trees with offspring law $\nu$. In each tree, conditional on the ordered tree through any given generation, the vertices of that generation have independent offspring counts with law $\nu$; the root is generation zero. For each forest use the breadth-first offspring code with one queue initially containing all $k$ roots in order. Concatenate the lists of code increments in the order $F_1,F_2,\ldots$, without reading any later list after an infinite list. The resulting sequence $(D_j)_{j\ge 1}$ is independent and identically distributed, with $D_j$ having the law of $X-1$ for $X$ of law $\nu$.

## Depends on

- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)

## Proof depends on

None.

## Sources

- L. Chaumont, “Breadth First Search Coding of Multitype Forests with Application to Lamperti Representation,” Séminaire de Probabilités XLVII, Lecture Notes in Mathematics, Springer (2015), pp. 561–584, doi:10.1007/978-3-319-18585-9_24; §3.4, proof of Theorem 5(2), author’s chapter p. 15, and (2) for the step distribution, in the single-type case.
