# Tiling systems and tilings with an initial condition

A *tiling system* $\mathbb T = \langle k, H, V\rangle$ consists of a number $k \in \mathbb N$ of tiles and a horizontal and a vertical compatibility relation $H, V \subseteq \{1, \dots, k\} \times \{1, \dots, k\}$. Let $S \subseteq \mathbb N$ be a downward-closed set, let $n \in S$, and let $\langle t_1, \dots, t_n\rangle \in \{1, \dots, k\}^n$, an *initial condition* of size $n$. A *$\mathbb T$-tiling of $S \times S$ with initial condition* $\langle t_1, \dots, t_n\rangle$ is a map $\mathrm{tile} : S \times S \to \{1, \dots, k\}$ such that $\mathrm{tile}(i, 0) = t_i$ for every $i \in \{1, \dots, n\}$ and, for all $i \in S$ with $i + 1 \in S$ and all $j \in S$,

$$
(\mathrm{tile}(i, j), \mathrm{tile}(i + 1, j)) \in H \qquad\text{and}\qquad (\mathrm{tile}(j, i), \mathrm{tile}(j, i + 1)) \in V.
$$

For $S = \mathbb N$, these are the solutions $\tau$ of the [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(\{1, \dots, k\}, H, V)$ with $\tau(i, 0) = t_i$ for every $i \in \{1, \dots, n\}$.

## Remarks

The source defines: "A *tiling system* $\mathbb T = \langle k, H, V\rangle$ consists of a number $k \in \mathbb N$ indicating the number of tiles, and horziontal and vertical compatibility relations $H, V \subseteq \{1, \ldots, k\} \times \{1, \ldots, k\}$. For a downward-closed set $S \subseteq \mathbb N$ of natural numbers, a $\mathbb T$-*tiling* of $S \times S$ with initial condition $\langle t_0, \ldots t_n\rangle \in \{1, \ldots, k\}^n$ for some $n \in S$ is a mapping $\mathsf{tile} : S \times S \to \{1, \ldots, k\}$ such that $\mathsf{tile}(i, 0) = t_i$ for $i \in \{1, \ldots, n\}$, and for all $i \in S$ with $i+1 \in S$ and all $j \in S$ holds $(\mathsf{tile}(i, j), \mathsf{tile}(i+1, j)) \in H$ as well as $(\mathsf{tile}(j, i), \mathsf{tile}(j, i+1)) \in V$." (p. 373). The printed $\langle t_0, \ldots t_n\rangle$ has $n + 1$ entries but lies in $\{1, \ldots, k\}^n$, and only $t_1, \dots, t_n$ are used; the page writes the initial condition as $\langle t_1, \dots, t_n\rangle$. The source does not relate its tilings to the quadrant tiling problem; the page adds the identification for $S = \mathbb N$.

The source's claims beyond the statement above. "We recall the following: • There is a tiling system $\mathbb T_{\mathrm{exp}}$ such that the following problem is NExpTime-hard: Given an initial condition of size $n$, does there exist a corresponding $\mathbb T_{\mathrm{exp}}$-tiling of $\{0, \ldots, 2^n - 1\} \times \{0, \ldots, 2^n - 1\}$? • There is a tiling system $\mathbb T_{\mathrm{und}}$ such that the following problem is undecidable: Given an initial condition of size $n$, does there exist a corresponding $\mathbb T_{\mathrm{und}}$-tiling of $\mathbb N \times \mathbb N$?" (p. 373). The source gives no proof and no reference for these claims.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 5, p. 373.
