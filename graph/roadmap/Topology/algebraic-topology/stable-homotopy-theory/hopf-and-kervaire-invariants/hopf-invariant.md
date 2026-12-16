# Integral Hopf invariant

For an integer $n \ge 2$ and a continuous map $f \colon S^{2n-1} \to S^n$, the integral Hopf invariant $H(f) \in \mathbb{Z}$ is the unique integer such that $x \smile x = H(f)\, y$ in $H^{2n}(C_f; \mathbb{Z})$, where $C_f = S^n \cup_f e^{2n}$ is the mapping cone of $f$ and $x, y$ are chosen generators of $H^n(C_f; \mathbb{Z})$ and $H^{2n}(C_f; \mathbb{Z})$.

Fix an integer $n \ge 2$ and a based continuous map $f \colon S^{2n-1} \to S^n$. Its mapping cone $C_f = S^n \cup_f D^{2n}$ is a CW complex with one $0$-cell, one $n$-cell, and one $2n$-cell, so its reduced integral cohomology is free cyclic in degrees $n$ and $2n$ and vanishes elsewhere:

$$
\widetilde{H}^q(C_f; \mathbb{Z}) \cong \begin{cases} \mathbb{Z} & \text{if } q = n \text{ or } q = 2n, \\ 0 & \text{otherwise.} \end{cases}
$$

Fix orientation generators $x \in H^n(C_f; \mathbb{Z})$ and $y \in H^{2n}(C_f; \mathbb{Z})$ induced by standard orientations of $S^n$ and $D^{2n}$. The **integral Hopf invariant** $H(f) \in \mathbb{Z}$ is the unique integer satisfying

$$
x \smile x = H(f)\, y \in H^{2n}(C_f; \mathbb{Z}).
$$

Reversing the orientation of $S^{2n-1}$ negates $y$ and hence $H(f)$, while reversing $x$ leaves $x \smile x$ unchanged; thus $|H(f)|$ is independent of orientation choices, and fixing standard orientations yields a group homomorphism $H \colon \pi_{2n-1}(S^n) \to \mathbb{Z}$. When $n \ge 3$ is odd, graded commutativity of the cup product gives $x \smile x = (-1)^{n^2} x \smile x = -x \smile x$, forcing $H(f) = 0$ for every $f \colon S^{2n-1} \to S^n$.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [The cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Graded commutativity of the cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product-graded-commutativity.md)

## Proof depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [The cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Graded commutativity of the cup product](../../homology-cohomology/singular-cohomology-and-cup-products/cup-product-graded-commutativity.md)
- [Cellular chains compute singular homology](../../homology-cohomology/cellular-homology-of-cw-complexes/cellular-homology.md)

## Sources

- H. Hopf, [“Über die Abbildungen von Sphären auf Sphären niedrigerer Dimension”](https://doi.org/10.4064/fm-25-1-427-440), *Fundamenta Mathematicae* **25** (1935), 427–440.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.B, pp. 427–428.
