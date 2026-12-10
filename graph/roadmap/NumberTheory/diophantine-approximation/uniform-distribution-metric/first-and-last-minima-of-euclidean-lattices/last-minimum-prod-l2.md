# The last minimum of an orthogonal direct sum of lattices

Let $E = E_1 \oplus E_2$ be the
orthogonal direct sum `WithLp 2 (E₁ × E₂)` of two finite-dimensional real inner product spaces and
$\Gamma_1 \subset E_1$, $\Gamma_2 \subset E_2$ lattices, so that $\Gamma = \Gamma_1 \oplus \Gamma_2$
(`ZLattice.prodL2`) is a lattice of $E$. Then, for the last minima,

$$\Lambda(\Gamma_1 \oplus \Gamma_2) = \max\bigl(\Lambda(\Gamma_1), \Lambda(\Gamma_2)\bigr).$$

The dimensions of $E_1$ and $E_2$ may be $0$.

The proof shows that the vectors of norm at most $r$ of $\Gamma$ span $E$ exactly when those of
$\Gamma_1$ and $\Gamma_2$ span $E_1$ and $E_2$: one direction projects to $E_1$ and $E_2$, the
other includes $E_1$ and $E_2$ into $E$.

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, p. 2070 (an orthogonal decomposition gives $\Lambda(\operatorname{Hom}_K(A \times B, C)) = \max(\Lambda(\operatorname{Hom}_K(A, C)), \Lambda(\operatorname{Hom}_K(B, C)))$), and the proof of Lemme 9.2, p. 2099.
