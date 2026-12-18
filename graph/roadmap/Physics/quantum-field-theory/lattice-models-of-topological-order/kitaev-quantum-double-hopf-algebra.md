# Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)

For any finite group $G$, the Drinfeld quantum double $D(G) = \mathbb{C}[G]^* \bowtie \mathbb{C}[G]$ is a finite-dimensional semisimple ribbon Hopf algebra whose representation category is ribbon equivalent to the Drinfeld center $\mathcal{Z}(\mathrm{Vec}_G)$.

Let $G$ be a finite group ($|G| \ge 1$). The **Drinfeld quantum double** $D(G)$ is the $|G|^2$-dimensional complex vector space with basis $\{P_h g : h, g \in G\}$ equipped with the multiplication, unit, comultiplication, counit, and antipode

$$
(P_{h_1} g_1)(P_{h_2} g_2) = \delta_{h_1, g_1 h_2 g_1^{-1}} P_{h_1} g_1 g_2, \qquad 1_{D(G)} = \sum_{h \in G} P_h 1,
$$

$$
\Delta(P_h g) = \sum_{h_1 h_2 = h} P_{h_1} g \otimes P_{h_2} g, \qquad \varepsilon(P_h g) = \delta_{h, 1}, \qquad S(P_h g) = P_{g^{-1} h^{-1} g} g^{-1},
$$

together with the universal $R$-matrix $R = \sum_{u, w \in G} P_u 1 \otimes P_w u \in D(G) \otimes D(G)$ (satisfying $R \Delta(x) = \Delta^{\mathrm{op}}(x) R$) and central ribbon element $v = \sum_{h \in G} P_h h^{-1}$.

**Theorem (Irreducible representations of $D(G)$ and Drinfeld-center equivalence).**

1. $D(G)$ is a semisimple quasitriangular ribbon Hopf algebra over $\mathbb{C}$.
2. Isomorphism classes of irreducible complex representations of $D(G)$ are in bijection with pairs $([c], \pi)$, where $[c] \subset G$ is a conjugacy class with representative $c \in G$ and $\pi \in \mathrm{Irr}(C_G(c))$ is an irreducible representation of the centralizer $C_G(c) = \{g \in G : gc = cg\}$. The representation $V_{([c], \pi)}$ has dimension $d_{([c], \pi)} = |[c]| \dim \pi$ and topological twist $\theta_{([c], \pi)} = \chi_\pi(c) / \dim \pi$ (where $\dim \pi \ge 1$).
3. The total number of simple objects equals the number of conjugacy orbits of commuting pairs in $G$ (equivalently, by Burnside's lemma, the number of pairwise-commuting triples divided by $|G|$):

$$
|\mathrm{Irr}(D(G))| = \sum_{[c]} |\mathrm{Irr}(C_G(c))| = \bigl|\operatorname{Hom}(\mathbb{Z}^2, G) / G\bigr| = \frac{|\{(g, h, k) \in G^3 : gh = hg,\; gk = kg,\; hk = kh\}|}{|G|}.
$$

4. There is a canonical ribbon (hence modular) equivalence $\mathrm{Rep}(D(G)) \simeq \mathcal{Z}(\mathrm{Vec}_G)$ with the [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) of [$\mathrm{Vec}_G$](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md).

## Depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)

## Proof depends on

- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)
- [Maschke's theorem](../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)

## Sources

- [A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, Section 6 (arXiv:quant-ph/9707021v1, Section 5)](https://doi.org/10.1016/s0003-4916(02)00018-0)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Section 3.2](https://doi.org/10.1090/ulect/021)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Section 7.14](https://doi.org/10.1090/surv/205)
