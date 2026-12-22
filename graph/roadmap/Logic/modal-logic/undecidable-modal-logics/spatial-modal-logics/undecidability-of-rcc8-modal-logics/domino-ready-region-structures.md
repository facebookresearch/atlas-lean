# Domino-ready region structures

For $i \geq 1$ let $\lambda(i) = \mathrm{pair}(i - 1)$, where $\mathrm{pair} : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ is the [diagonal enumeration of the quadrant grid](../../products-of-modal-logics/diagonal-enumeration-of-the-quadrant-grid.md); thus $\lambda(1), \dots, \lambda(6)$ are $(0, 0)$, $(1, 0)$, $(0, 1)$, $(2, 0)$, $(1, 1)$ and $(0, 2)$. The position $\lambda(j)$ is *reached from $\lambda(i)$ by one step to the right* when $\lambda(i) = (x, y)$ and $\lambda(j) = (x + 1, y)$ for some $x, y \in \mathbb{N}$.

A [region structure](general-region-structures.md) $\mathfrak{R}$ with set of regions $W$ is *domino ready* if there are sequences $x_1, x_2, \dots$ and $y_1, y_2, \dots$ of elements of $W$ with the following properties for all $i, j \geq 1$:

1. $x_i \mathrel{\mathrm{tpp}} x_{i+1}$;
2. $x_i \mathrel{\mathrm{ntpp}} x_j$ if $j > i + 1$;
3. $x_{2i-1} \mathrel{\mathrm{tpp}} y_i$;
4. $y_i \mathrel{\mathrm{tpp}} x_{2j-1}$ if and only if $\lambda(j)$ is reached from $\lambda(i)$ by one step to the right;
5. $y_i \mathrel{\mathrm{ntpp}} y_j$ if $j > i$,

where $\mathrm{tpp}$ and $\mathrm{ntpp}$ are the relations $\mathrm{tpp}^{\mathfrak{R}}$ and $\mathrm{ntpp}^{\mathfrak{R}}$ of $\mathfrak{R}$.

## Remarks

The page states Definition 9 of the source (p. 20). The source fixes an enumeration $\lambda$ of the positions of the first quadrant, from the positive integers to $\mathbb{N} \times \mathbb{N}$, by its Figure 4, and prints $\lambda(1) = (0, 0)$, $\lambda(2) = (1, 0)$, $\lambda(3) = (1, 1)$ (p. 13); it remarks that, in this enumeration, the position directly above a given one is reached by a step to the right followed by one step forward in the enumeration (p. 13). Its Figure 4 (p. 13) numbers the positions $(0, 0)$, $(1, 0)$, $(0, 1)$, $(2, 0)$, $(1, 1)$ and $(0, 2)$ with 1 to 6, and its proof of Lemma 8 takes position 2 to lie on the floor and position 3 on the wall (p. 18), where the wall is $\{0\} \times \mathbb{N}$ (p. 14). The page reads the enumeration of Figure 4 as $\lambda(i) = \mathrm{pair}(i - 1)$ and departs from the printed $\lambda(3) = (1, 1)$, which disagrees with Figure 4.

## Depends on

- [General region structures](general-region-structures.md)
- [Diagonal enumeration of the quadrant grid](../../products-of-modal-logics/diagonal-enumeration-of-the-quadrant-grid.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, p. 13 (the enumeration $\lambda$ and Figure 4), p. 14 (the wall), p. 18 (positions 2 and 3), and Definition 9, p. 20.
