# Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$

Fix $\kappa' > 4$, and set $\kappa := 16/\kappa' \in (0, 4)$ and $\chi := \frac{2}{\sqrt{\kappa}} - \frac{\sqrt{\kappa}}{2}$. Let $h$ be a whole-plane Gaussian free field with values defined modulo a global additive constant in $2\pi\chi\mathbb{Z}$. For $z \in \mathbb{C}$, let $\eta_z^L$ (respectively $\eta_z^R$) be the flow line of $h$ started from $z$ with angle $\frac{\pi}{2}$ (respectively $-\frac{\pi}{2}$); it has the law of a whole-plane $\mathrm{SLE}_\kappa(2 - \kappa)$ process from $z$ to $\infty$. For $z, w \in \mathbb{C}$ the flow lines $\eta_w^L$ and $\eta_z^L$ almost surely merge, and $w$ comes before $z$ if $\eta_w^L$ merges into $\eta_z^L$ on its right side (equivalently, if $\eta_w^R$ merges into $\eta_z^R$ on its left side).

Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$ is the unique continuous, non-self-crossing and non-self-tracing curve, up to increasing reparameterization, that visits the points of a deterministic countable dense set $(z_n)$ in this order, with the visiting times dense in the time domain. The curve exists, does not depend on the choice of $(z_n)$ and is almost surely determined by $h$. For each fixed $z \in \mathbb{C}$, the flow lines $\eta_z^L$ and $\eta_z^R$ are the left and right sides of the outer boundary of the curve stopped upon hitting $z$.

## Expansion

Break this definition into pages for:

1. **Interior flow lines of a whole-plane GFF.** The whole-plane GFF as a random distribution modulo a global additive constant in $2\pi\chi\mathbb{Z}$, and its coupling with the flow line from an interior point, a whole-plane $\mathrm{SLE}_\kappa(2 - \kappa)$ process.
2. **Interaction of flow lines.** Two flow lines cross at most once; whole-plane flow lines with the same angle almost surely merge and do not separate afterwards; the flow lines with a common angle from a countable dense set form a planar tree that determines the field.
3. **Chordal space-filling $\mathrm{SLE}_{\kappa'}(\rho_1; \rho_2)$.** For $\kappa'>4$, take a Jordan domain with distinct boundary endpoints $y,x$ and the GFF boundary data for which the counterflow from $y$ to $x$ is a chordal $\mathrm{SLE}_{\kappa'}(\rho_1; \rho_2)$ with $-2<\rho_i<\kappa'/2-2$. The space-filling curve between those endpoints exists, has law independent of the dense set, and determines the field and is determined by it.
4. **The whole-plane curve.** Splice it from chordal space-filling curves: in the two regions cut out by the flow and dual flow lines from $0$ when $\kappa' \ge 8$, and in the countably many pockets they cut out when $\kappa' \in (4, 8)$. Prove that the result is continuous and transient: the preimage of every bounded set is bounded.

## Depends on

- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

The whole-plane field, flow-line interactions and chordal construction are the prerequisites named in the expansion.

## Sources

- B. Duplantier, J. Miller and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [doi:10.24033/ast.1149](https://doi.org/10.24033/ast.1149); read in arXiv:1409.7055v4: §1.4.1, pp. 24–26, for the definition (the authors credit the construction and its properties to Miller and Sheffield), footnote 4 on p. 26 for the splicing construction of the whole-plane curve, and Lemma 8.11, p. 144, for its transience.
- J. Miller and S. Sheffield, *Imaginary geometry IV: interior rays, whole-plane reversibility, and space-filling trees*, Probab. Theory Related Fields 169 (2017), 729–869, [doi:10.1007/s00440-017-0780-2](https://doi.org/10.1007/s00440-017-0780-2); read in arXiv:1302.4738v2: Theorem 1.1, p. 13 (interior flow lines); Theorem 1.7, p. 21, and Theorems 1.9 and 1.10, p. 26 (crossing, merging and the tree of flow lines); §1.2.3, pp. 29–33, Theorem 1.16, p. 33, and §4.3, Figure 4.10 and Theorem 4.12, p. 128 (space-filling curves, increasing reparameterization, and the force-parameter and boundary-data conventions); §2.2, p. 46 (the whole-plane GFF modulo a global additive constant in $r\mathbb{Z}$).
