# Gaussian elimination lemma for cochain complexes in an additive category

If an entry in the differential matrix of a cochain complex in an additive category is an isomorphism $\phi : B \xrightarrow{\sim} D$, then cancelling the contractible summand $B \xrightarrow{\phi} D$ and replacing the complementary block $\varepsilon$ by its Schur complement $\varepsilon - \gamma \phi^{-1} \delta$ yields a chain-homotopy equivalent complex.

**Lemma (Bar-Natan 2007, Lemma 4.2).** Let $\mathcal{A}$ be an additive category, and let $(C^\bullet, d)$ be a cochain complex in $\mathcal{A}$ containing a four-term segment of the form

$$
\cdots \longrightarrow A \xrightarrow{\binom{\alpha}{\beta}} B \oplus C \xrightarrow{\begin{pmatrix} \phi & \delta \\ \gamma & \varepsilon \end{pmatrix}} D \oplus E \xrightarrow{(\mu \; \nu)} F \longrightarrow \cdots
$$

where $\phi : B \to D$ is an isomorphism in $\mathcal{A}$. Define a new cochain complex $(\widetilde{C}^\bullet, \widetilde{d})$ identical to $C^\bullet$ outside these degrees, with $B \oplus C$ replaced by $C$, $D \oplus E$ replaced by $E$, and segment

$$
\cdots \longrightarrow A \xrightarrow{\beta} C \xrightarrow{\varepsilon - \gamma \phi^{-1} \delta} E \xrightarrow{\nu} F \longrightarrow \cdots.
$$

Then $(\widetilde{C}^\bullet, \widetilde{d})$ is a cochain complex (i.e., $(\varepsilon - \gamma \phi^{-1} \delta) \circ \beta = 0$ and $\nu \circ (\varepsilon - \gamma \phi^{-1} \delta) = 0$) and is strongly deformation-retract chain-homotopy equivalent to $(C^\bullet, d)$. Explicitly, the chain isomorphism $C^\bullet \cong \widetilde{C}^\bullet \oplus (0 \to B \xrightarrow{\phi} D \to 0)$ splits off the contractible two-term complex.

## Depends on

- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Homotopy equivalence of homological complexes](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Proof depends on

- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Homotopy equivalence of homological complexes](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Sources

- D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007), no. 3, 243-255, Lemma 4.2, [doi:10.1142/S0218216507005294](https://doi.org/10.1142/S0218216507005294).
