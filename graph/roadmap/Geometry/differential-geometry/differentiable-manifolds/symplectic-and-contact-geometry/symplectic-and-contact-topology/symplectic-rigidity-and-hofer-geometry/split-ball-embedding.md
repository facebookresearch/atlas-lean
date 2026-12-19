# Split-ball embedding over two planar rectangles

**Lemma (Lalonde–McDuff, §2, Lemma 2.1).** Let $n\ge 1$ and $0<a<C$. Write $B^{2k}(b)$ for the open standard symplectic ball of radius $\sqrt{b/\pi}$ in $\mathbb R^{2k}$. Let $P_1$ and $P_2$ be disjoint planar rectangles of areas $C-a$ and $a$, respectively, and let $L$ be a line segment joining them and otherwise disjoint from them. Set

$$
Z=\bigl(B^{2n}(C)\times P_1\bigr)\cup\bigl(B^{2n}(a)\times(L\cup P_2)\bigr).
$$

Every open neighborhood of $Z$ in standard symplectic $\mathbb R^{2n}\times\mathbb R^2$ admits a symplectic embedding of $B^{2n+2}(C)$.

**Proof idea (Lemma 2.1).** Project $B^{2n+2}(C)$ onto its last two coordinates $z$. Over $z$ the fiber is a concentric ball of capacity $C-\pi|z|^2$, so only over the inner disk of area $C-a$ can the fiber exceed capacity $a$. Use an area-preserving embedding of the base disk into a neighborhood of $P_1\cup L\cup P_2$ that sends that inner disk into a neighborhood of $P_1$. Taking the product with the identity on the first $2n$ coordinates places the large fibers over the first rectangle and fits the remaining fibers into the narrow part of the model.

## Depends on

- [Gromov width of a symplectic manifold](gromov-width.md)

## Sources

- F. Lalonde and D. McDuff, *The geometry of symplectic energy*, Ann. of Math. 141 (1995), 349–371, §2, Lemma 2.1 and its proof, [doi:10.2307/2118524](https://doi.org/10.2307/2118524).
