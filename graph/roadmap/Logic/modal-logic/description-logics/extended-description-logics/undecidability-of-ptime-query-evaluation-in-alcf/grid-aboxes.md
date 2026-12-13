# Grid ABoxes of a finite rectangle tiling problem

Let $\mathfrak P = (\mathfrak T, H, V)$ be an instance of the [finite rectangle tiling problem](finite-rectangle-tiling-problem.md), with the tile types regarded as concept names and $\Sigma_g$ the signature of its [grid TBox](grid-tbox-of-a-tiling-problem.md). A $\Sigma_g$-[ABox](aboxes-under-the-standard-name-assumption.md) $\mathcal A$ is a *grid ABox* with *initial individual* $a$ if there are a tiling $f$ for $\mathfrak P$ with domain $\{0, \dots, n\} \times \{0, \dots, m\}$ and a bijection $g : \{0, \dots, n\} \times \{0, \dots, m\} \to \mathsf{Ind}(\mathcal A)$ with $g(0, 0) = a$ such that:

- for all $j \le n$, $k \le m$ and $T \in \mathfrak T$: $T(g(j, k)) \in \mathcal A$ if and only if $T = f(j, k)$;
- for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $x(b_1, b_2) \in \mathcal A$ if and only if $\hat x(b_2, b_1) \in \mathcal A$, if and only if $(b_1, b_2) = (g(j, k), g(j + 1, k))$ for some $j < n$ and $k \le m$;
- for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $y(b_1, b_2) \in \mathcal A$ if and only if $\hat y(b_2, b_1) \in \mathcal A$, if and only if $(b_1, b_2) = (g(j, k), g(j, k + 1))$ for some $j \le n$ and $k < m$.

## Remarks

The source states: "Call a $\Sigma_g$-ABox $\mathcal A$ an grid ABox (with initial individual $a$) if $\mathcal A$ represents a grid along with a proper tiling for $\mathfrak P$. In detail, we require that there is a tiling $f$ for $\mathfrak P$ with domain $\{0, \dots, n\} \times \{0, \dots, m\}$ and a bijection $g : \{0, \dots, n\} \times \{0, \dots, m\} \to \mathsf{Ind}(\mathcal A)$ with $g(0, 0) = a$ such that • for all $j < n$, $k \le m$: $T(g(j, k)) \in \mathcal A$ iff $T = f(j, k)$; • for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $x(b_1, b_2) \in \mathcal A$ iff $\hat x(b_2, b_1) \in \mathcal A$ iff there are $j < n$, $k \le m$ such that $(b_1, b_2) = (g(j, k), g(j + 1, k))$; • for all $b_1, b_2 \in \mathsf{Ind}(\mathcal A)$: $y(b_1, b_2) \in \mathcal A$ iff $\hat y(b_2, b_1) \in \mathcal A$ iff there are $j \le n$, $k < m$ such that $(b_1, b_2) = (g(j, k), g(j, k + 1))$." (p. 38). The page takes the tile assertions over all columns $j \le n$, where the source prints "for all $j < n$", which leaves the last column, and with it the final tile at $g(n, m)$, without tile assertions.

The source's claims beyond the statement above. "Clearly, if $\mathfrak P$ admits a tiling then a grid ABox exists and for any grid ABox $\mathcal A$, $\mathcal T_{\mathfrak P}, \mathcal A \models A(a)$ for the (uniquely determined) initial individual $a$ of $\mathcal A$." (p. 38).

## Depends on

- [The finite rectangle tiling problem](finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (grid ABoxes).
