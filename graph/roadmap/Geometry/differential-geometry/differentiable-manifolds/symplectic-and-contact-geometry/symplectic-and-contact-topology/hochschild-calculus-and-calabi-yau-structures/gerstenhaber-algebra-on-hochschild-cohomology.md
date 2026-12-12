# Gerstenhaber algebra structure on Hochschild cohomology

The Hochschild cohomology $HH^*(\mathcal A)$ of any $A_\infty$-category carries a degree-$0$ graded-commutative associative cup product and a degree-$(-1)$ graded Lie bracket (the Gerstenhaber bracket) linked by a graded Poisson Leibniz identity.

Let $\mathcal A$ be a small $A_\infty$-category over a commutative ring $R$ and let $CC^*(\mathcal A) = CC^*(\mathcal A, \mathcal A_\Delta)$ be its Hochschild cochain complex.

1. **Gerstenhaber pre-Lie product and bracket:** For homogeneous cochains $\phi \in CC^r(\mathcal A)$ and $\psi \in CC^s(\mathcal A)$, their pre-Lie composition $(\phi \circ \psi) \in CC^{r+s-1}(\mathcal A)$ sums all insertions of $\psi$ into a single input slot of $\phi$:

$$
(\phi \circ \psi)^d(a_d, \dots, a_1) = \sum_{m, n} (-1)^{(s - 1)\maltese_n} \phi^{d-m+1}\bigl(a_d, \dots, \psi^m(a_{n+m}, \dots, a_{n+1}), \dots, a_1\bigr).
$$

Its graded commutator $[\phi, \psi] = \phi \circ \psi - (-1)^{(r-1)(s-1)} \psi \circ \phi$ satisfies the graded Jacobi identity and makes $(CC^*(\mathcal A)[1], d_{CC}, [\cdot, \cdot])$ a differential graded Lie algebra (with $d_{CC}\phi = [\mu, \phi]$ where $\mu = \sum_{d \ge 1} \mu^d$).

2. **Cup product:** The **cup product** $\phi \cup \psi \in CC^{r+s}(\mathcal A)$ inserts $\phi$ and $\psi$ into two slots of $\mu$:

$$
(\phi \cup \psi)^d(a_d, \dots, a_1) = \sum (-1)^{\dagger} \mu^k\bigl(a_d, \dots, \phi(a_{i+p}, \dots), \dots, \psi(a_{j+q}, \dots), \dots, a_1\bigr),
$$

with Koszul sign $\dagger = r \maltese_{i} + s \maltese_{j}$ determined by moving $\phi$ and $\psi$ past the shifted inputs to their right. It is a cochain map with respect to $d_{CC}$.

3. **Gerstenhaber algebra on cohomology:** Passing to cohomology $HH^*(\mathcal A)$, the operations $\cup$ and $[\cdot, \cdot]$ satisfy three axioms: $(HH^*(\mathcal A), \cup)$ is an associative graded-commutative algebra ($[\phi] \cup [\psi] = (-1)^{rs} [\psi] \cup [\phi]$); $(HH^*(\mathcal A)[1], [\cdot, \cdot])$ is a graded Lie algebra of degree $-1$; and $[\phi, -]$ acts as a graded derivation of degree $r - 1$ for the cup product, $[\phi, \psi \cup \eta] = [\phi, \psi] \cup \eta + (-1)^{(r-1)s} \psi \cup [\phi, \eta]$.

## Depends on

- [Hochschild cochain complex of an $A_\infty$-category](hochschild-cochain-complex-of-an-a-infinity-category.md)

## Proof depends on

- [Hochschild cochain complex of an $A_\infty$-category](hochschild-cochain-complex-of-an-a-infinity-category.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](../a-infinity-structures-and-homological-perturbation/a-infinity-bar-construction-and-coderivations.md)

## Sources

- M. Gerstenhaber, *The cohomology structure of an associative ring*, Ann. of Math. (2) 78 (1963), 267–288, §5–8, [doi:10.2307/1970343](https://doi.org/10.2307/1970343).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1e, [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §11.1–11.2, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
