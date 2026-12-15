# Periodic tilings of the quadrant

A solution $\tau : \mathbb N \times \mathbb N \to T$ of a [quadrant tiling instance](quadrant-tiling-problem.md) $P = (T, H, V)$ is *periodic* if it has a horizontal period $h$ and a vertical period $v$: integers $h, v \geq 1$ such that

$$
\tau(i, j) = \tau(i + h, j) = \tau(i, j + v) \qquad \text{for all } i, j \in \mathbb N.
$$

The instance $P$ *admits a periodic tiling of $\mathbb N \times \mathbb N$* if it has a periodic solution.

## Remarks

Börger, Grädel and Gurevich define a domino system $(D, H, V)$ and a tiling of $\mathbb Z \times \mathbb Z$, $\mathbb N \times \mathbb N$ or $\mathbb Z_t \times \mathbb Z_t$ by it with $H$ constraining horizontal neighbors and $V$ vertical ones (Definition 3.1.2, p. 89), and call such a tiling periodic when it admits a positive period both horizontally and vertically (Definition 3.1.5, p. 90). Kazakov gives the same condition for $\mathbb N \times \mathbb N$: a domino system $\mathcal D = (D, H, V)$ admits a periodic tiling when some tiling $\tau : \mathbb N \times \mathbb N \to D$ in the sense of his Definition 3.4.1 also satisfies his condition (iii), that $\tau(i + n, j) = \tau(i, j) = \tau(i, j + m)$ for all $i, j \geq 0$ and some natural numbers $n, m > 0$ (§3.4, p. 77). His Definition 3.4.1 (p. 76) attaches $V$ to the first coordinate and $H$ to the second: its condition (i) asks for $(\tau(i, j), \tau(i + 1, j)) \in V$ and its condition (ii) for $(\tau(i, j), \tau(i, j + 1)) \in H$. The page follows the orientation of the linked page and of Börger, Grädel and Gurevich, with $H$ on the first coordinate, not Kazakov's.

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): Section 3.1.1, Definition 3.1.2 (p. 89) and Definition 3.1.5 (p. 90).
- Y. Kazakov, *Saturation-based decision procedures for extensions of the guarded fragment*, doctoral thesis, Universität des Saarlandes, 2006; read in the [author's copy](https://www.cs.ox.ac.uk/people/yevgeny.kazakov/publications/thesis/Kazakov06phd.pdf): Section 3.4, Definition 3.4.1 (p. 76) and the periodic tiling problem (p. 77).
