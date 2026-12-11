# Reduced Khovanov homology of a based link

Choosing a basepoint on a link diagram equips $C(D; R)$ with a chain-level $A_R$-module action whose subcomplex $X \cdot C(D; R)\{1\}$ defines the reduced Khovanov homology $\widetilde{\operatorname{Kh}}^{i,j}(L, p; R)$ categorifying the normalized Jones polynomial.

Let $(D, p)$ be a nonempty oriented link diagram with a basepoint $p$ lying away from all crossings. In every smoothing state $\alpha \in \{0, 1\}^c$, there is a unique circle $C_p(\alpha)$ containing $p$. Multiplication by $X \in A_R$ on the tensor factor $A_R$ corresponding to $C_p(\alpha)$ defines an $R$-linear chain map $\mu_X : C^{i,j}(D; R) \to C^{i, j-2}(D; R)$ (commuting with all merge and split differentials by associativity and the Frobenius identity) with $\mu_X^2 = 0$.

The *reduced Khovanov cochain complex* is the subcomplex

$$
\widetilde{C}^{i,j}(D, p; R) = \bigl(X \cdot C(D; R)\{1\}\bigr)^{i,j} \subset C^{i, j-1}(D; R),
$$

equivalently isomorphic to the quotient $C(D; R)\{-1\} / (X \cdot C(D; R)\{-1\})$. Its cohomology $\widetilde{\operatorname{Kh}}^{i,j}(L, p; R) = H^i(\widetilde{C}^{\bullet, j}(D, p; R))$ is an ambient-isotopy invariant of the based link $(L, p)$ (independent of $p$ for a knot $K$), satisfies $\chi_q(\widetilde{\operatorname{Kh}}(L, p)) = V_L^{\mathrm{BN}}(q) = V_L(t)\big|_{t^{1/2} = -q}$, and sits in a long exact sequence of bigraded $R$-modules induced by $0 \to \widetilde{C}(D, p; R)\{-1\} \to C(D; R) \to \widetilde{C}(D, p; R)\{1\} \to 0$:

$$
\cdots \longrightarrow \widetilde{\operatorname{Kh}}^{i, j+1}(L, p; R) \longrightarrow \operatorname{Kh}^{i, j}(L; R) \longrightarrow \widetilde{\operatorname{Kh}}^{i, j-1}(L, p; R) \xrightarrow{\delta} \widetilde{\operatorname{Kh}}^{i+1, j+1}(L, p; R) \longrightarrow \cdots.
$$

Over $\mathbb{F}_2$, the connecting homomorphism vanishes and unreduced homology splits as $\operatorname{Kh}(L; \mathbb{F}_2) \cong \widetilde{\operatorname{Kh}}(L, p; \mathbb{F}_2)\{1\} \oplus \widetilde{\operatorname{Kh}}(L, p; \mathbb{F}_2)\{-1\}$ (Shumakovitch 2014); over $\mathbb{Q}$, the connecting homomorphism can be nonzero (for example, on the trefoil $T_{2,3}$, $\dim_{\mathbb{Q}} \widetilde{\operatorname{Kh}}(T_{2,3}; \mathbb{Q}) = 3$ whereas $\dim_{\mathbb{Q}} \operatorname{Kh}(T_{2,3}; \mathbb{Q}) = 4$).

## Depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](khovanov-decategorification-jones-polynomial.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)

## Sources

- M. Khovanov, *Patterns in knot cohomology, I*, Experiment. Math. 12 (2003), no. 3, 365-374, Section 3, [doi:10.1080/10586458.2003.10504505](https://doi.org/10.1080/10586458.2003.10504505).
- A. N. Shumakovitch, *Torsion of Khovanov homology*, Fund. Math. 225 (2014), 343-364, Section 3.2, [doi:10.4064/fm225-1-16](https://doi.org/10.4064/fm225-1-16).
