# Grid ABoxes of a finite rectangle tiling problem

Let $\mathfrak P = (\mathfrak T, H, V)$ be a [finite rectangle tiling](finite-rectangle-tiling-problem.md) instance, with the tile types regarded as concept names and $\Sigma_g$ the signature of its [grid TBox](grid-tbox-of-a-tiling-problem.md). A $\Sigma_g$-[ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ is a *grid ABox* with *initial individual* $a$ if there are a tiling $f$ for $\mathfrak P$ with domain $\{0, \dots, n\} \times \{0, \dots, m\}$ and a bijection $g : \{0, \dots, n\} \times \{0, \dots, m\} \to \mathsf{Ind}(\mathcal A)$ with $g(0, 0) = a$ such that:

- for all $j \le n$, $k \le m$ and $T \in \mathfrak T$: $T(g(j, k)) \in \mathcal A$ if and only if $T = f(j, k)$;
- for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $x(b_1, b_2) \in \mathcal A$ if and only if $\hat x(b_2, b_1) \in \mathcal A$, if and only if $(b_1, b_2) = (g(j, k), g(j + 1, k))$ for some $j < n$ and $k \le m$;
- for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $y(b_1, b_2) \in \mathcal A$ if and only if $\hat y(b_2, b_1) \in \mathcal A$, if and only if $(b_1, b_2) = (g(j, k), g(j, k + 1))$ for some $j \le n$ and $k < m$.

## Remarks

The source's claims beyond the statement above. The source observes that a grid ABox exists whenever $\mathfrak P$ admits a tiling, and that $\mathcal T_{\mathfrak P}, \mathcal A \models A(a)$ holds for every grid ABox $\mathcal A$ and its initial individual $a$, which $\mathcal A$ determines uniquely (p. 38). The page takes the tile assertions over all columns $j \le n$, where the source's first condition has the bound $j < n$, which would leave the last column, and with it the final tile at $g(n, m)$, without tile assertions.

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (grid ABoxes).
