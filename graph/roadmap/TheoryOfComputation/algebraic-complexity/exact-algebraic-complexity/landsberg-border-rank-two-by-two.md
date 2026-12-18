# Landsberg: the border rank of 2×2 matrix multiplication is seven

Landsberg proved that the border rank of the two by two matrix multiplication tensor is seven, so approximate bilinear algorithms give no savings over Strassen for 2×2 matrices.

**Theorem (Landsberg, 2006).** Over $\mathbb{C}$, the border rank of the matrix multiplication tensor $\langle 2, 2, 2 \rangle \in \mathbb{C}^4 \otimes \mathbb{C}^4 \otimes \mathbb{C}^4$, that is the least $r$ such that $\langle 2,2,2 \rangle$ is a limit of tensors of rank at most $r$, equals $7$. Since tensor rank is at least border rank, over $\mathbb{C}$ this strengthens the lower bound $7$ on the rank of $\langle 2,2,2 \rangle$; the rank lower bound itself holds over every field.

## Expansion

The upper bound is Strassen's rank-$7$ decomposition. For the lower bound, Landsberg shows that the sixth secant variety $\sigma_6(\mathrm{Seg}(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$ does not contain $[\langle 2,2,2 \rangle]$ by analysing the possible limits of six points on the Segre variety using the large symmetry group $\mathrm{GL}_2^{\times 3}$ of the tensor: every degeneration is normalized to a fixed point of a Borel subgroup, and the finitely many normal forms are excluded one by one.

Key unstated prerequisites needed before this node is ready for formalization:

- Border rank and secant varieties of the Segre variety.
- The symmetry group of the matrix multiplication tensor and Borel fixed-point reductions.

## Depends on

- [Landsberg–Ottaviani lower bound on the border rank of matrix multiplication](../border-complexity-and-geometric-complexity-theory/border-rank-mm-lower.md)

## Proof depends on

- [Landsberg–Ottaviani lower bound on the border rank of matrix multiplication](../border-complexity-and-geometric-complexity-theory/border-rank-mm-lower.md)

## Sources

- J. M. Landsberg, "The border rank of the multiplication of 2×2 matrices is seven", Journal of the American Mathematical Society 19(2) (2006), 447–459, [doi:10.1090/S0894-0347-05-00506-0](https://doi.org/10.1090/S0894-0347-05-00506-0) (main theorem, stated in the abstract and Section 1).
