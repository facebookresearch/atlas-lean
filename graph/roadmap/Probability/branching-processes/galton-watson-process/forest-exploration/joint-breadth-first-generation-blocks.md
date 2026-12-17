# Each generation is a finite block of the joint breadth-first order

Let $F$ be an ordered list of $k\ge 1$ disjoint rooted trees, each vertex having a finite ordered list of children. Use one first-in–first-out queue for the whole forest, starting with the roots in order and appending each removed vertex’s children in order. For each integer $g\ge 0$, let $G_g$ be the vertices whose distance in edges from their own tree’s root is $g$. Then $G_g$ is finite. With $B_g=\sum_{h=0}^{g-1}|G_h|$ and $B_0=0$, the vertices of $G_g$ are exactly those removed at steps $B_g+1,\ldots,B_g+|G_g|$, with no steps in the block if $G_g$ is empty. Thus every vertex is removed exactly once, whether the forest is finite or infinite.

## Depends on

- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)

## Proof depends on

None.

## Sources

- L. Chaumont, “Breadth first search coding of multitype forests with application to Lamperti representation,” Séminaire de Probabilités XLVII, Lecture Notes in Mathematics 2137, Springer, 2015, doi:10.1007/978-3-319-18585-9_24. Author’s version: §3.1 and Fig. 2, pp. 7–8; §3.2, generation-by-generation construction in the proof of Theorem 4, p. 12; §3.3, (16) and Lemma 2, (20)–(21), pp. 12–13.
