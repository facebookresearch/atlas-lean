# Braiding R-symbols and the skeletal hexagon equations

In a braided fusion category with fixed splitting-space bases, the braiding isomorphism $c_{X_a, X_b} : X_a \otimes X_b \xrightarrow{\sim} X_b \otimes X_a$ is represented by invertible $R$-matrices $R^{ab}_c$ satisfying two skeletal hexagon equations with the $F$-symbols.

Let $\mathbb{F}$ be an algebraically closed field and let $\mathcal{B}$ be a braided [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) equipped with braiding natural isomorphisms $c_{X,Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ and skeletal [$F$-symbols](f-symbols-and-pentagon-equation.md) $[F^{abc}_d]$ relative to chosen bases of the splitting spaces $V_{ab}^c = \operatorname{Hom}_{\mathcal{B}}(X_c, X_a \otimes X_b)$.

For every triple $a, b, c \in \mathrm{Irr}(\mathcal{B})$, post-composition with $c_{X_a, X_b}$ defines an invertible $\mathbb{F}$-linear map

$$
R^{ab}_c : V_{ab}^c \xrightarrow{\sim} V_{ba}^c, \qquad \phi \longmapsto c_{X_a, X_b} \circ \phi.
$$

Its matrix entries $[R^{ab}_c]_{\mu\nu} \in \mathbb{F}$ in the chosen bases are the **$R$-symbols** (nonzero scalars $R^{ab}_c \in \mathbb{F}^\times$ whenever $N_{ab}^c = 1$). Compatibility of the braiding with the unitors forces $R^{1 a}_a = R^{a 1}_a = 1$.

The two hexagon axioms of a braided monoidal category translate directly into the **skeletal hexagon equations**. Under the splitting-space convention $F^{abc}_d : \bigoplus_e V_{ab}^e \otimes_{\mathbb{F}} V_{ec}^d \xrightarrow{\sim} \bigoplus_g V_{bc}^g \otimes_{\mathbb{F}} V_{ag}^d$, in the multiplicity-free case ($N_{xy}^z \in \{0,1\}$), for every admissible $a, b, c, d, e, f \in \mathrm{Irr}(\mathcal{B})$,

$$
R^{ab}_e [F^{bac}_d]_{e,f} R^{ac}_f = \sum_{g \in \mathrm{Irr}(\mathcal{B})} [F^{abc}_d]_{e,g} R^{ag}_d [F^{bca}_d]_{g,f},
$$

$$
(R^{ba}_e)^{-1} [F^{bac}_d]_{e,f} (R^{ca}_f)^{-1} = \sum_{g \in \mathrm{Irr}(\mathcal{B})} [F^{abc}_d]_{e,g} (R^{ga}_d)^{-1} [F^{bca}_d]_{g,f},
$$

with the corresponding matrix products in the general multiplicity case. In particular, the fusion ring $K_0(\mathcal{B})$ of a braided fusion category is commutative ($N_{ab}^c = N_{ba}^c$), and the $R$-symbols satisfy the braid (Yang–Baxter) relation automatically as a consequence of naturality and the hexagons.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [F-symbols and the skeletal pentagon equation](f-symbols-and-pentagon-equation.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [F-symbols and the skeletal pentagon equation](f-symbols-and-pentagon-equation.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 8.1 and 8.2](https://doi.org/10.1090/surv/205)
- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Appendix E.3](https://doi.org/10.1016/j.aop.2005.10.005)
