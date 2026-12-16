# The finite rectangle tiling problem

The *finite rectangle tiling problem* takes as instances the triples $\mathfrak P = (\mathfrak T, H, V)$ in which $\mathfrak T$ is a finite set of *tile types* that contains an *initial tile* $T_{\mathsf{init}}$, which belongs in the lower left corner, as well as a *final tile* $T_{\mathsf{final}}$, which belongs in the upper right corner, and $H \subseteq \mathfrak T \times \mathfrak T$ and $V \subseteq \mathfrak T \times \mathfrak T$ are relations, the *horizontal* and the *vertical matching relation*. A map $f : \{0, \dots, n\} \times \{0, \dots, m\} \to \mathfrak T$, for some $n, m \geq 0$, is a *tiling* for $\mathfrak P$ if

- $f(0, 0) = T_{\mathsf{init}}$ and $f(n, m) = T_{\mathsf{final}}$;
- $(f(i, j), f(i + 1, j)) \in H$ for all $i < n$ and $j \le m$;
- $(f(i, j), f(i, j + 1)) \in V$ for all $i \le n$ and $j < m$.

$\mathfrak P$ *admits a tiling* if there is a tiling for $\mathfrak P$, and the finite rectangle tiling problem asks, given an instance, whether it admits a tiling. The sizes $n$ and $m$ are not part of the instance, and $n = 0$ or $m = 0$ is allowed; for $n = m = 0$ the corner conditions require $T_{\mathsf{init}} = T_{\mathsf{final}}$.

The page assumes that tile types are drawn from a fixed countable set $t_1, t_2, \dots$, so that instances, with their two distinguished tiles, are coded by natural numbers through a coding computable in both directions.

## Remarks

The source's claims beyond the statement above. The source asserts the undecidability of the problem without proof or citation (p. 37). The page reads the vertical condition as ranging over $i \le n$ and $j < m$, the vertically adjacent positions of the rectangle, where the source's bound is $i < m$; the source fixes no coding of instances, and the page adds the coding above.

## Depends on

None.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 37 (the finite rectangle tiling problem).
- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866: Section 4, p. 19, which defines the same problem with the same misprint in the vertical condition and also states its undecidability without proof or citation.
