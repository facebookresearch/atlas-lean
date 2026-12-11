# Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$

Fix $\kappa' > 4$, and set $\kappa := 16/\kappa' \in (0, 4)$ and $\chi := \frac{2}{\sqrt{\kappa}} - \frac{\sqrt{\kappa}}{2}$. Let $h$ be a whole-plane Gaussian free field with values defined modulo a global additive constant in $2\pi\chi\mathbb{Z}$. For $z \in \mathbb{C}$, let $\eta_z^L$ (respectively $\eta_z^R$) be the flow line of $h$ started from $z$ with angle $\frac{\pi}{2}$ (respectively $-\frac{\pi}{2}$); it has the law of a whole-plane $\mathrm{SLE}_\kappa(2 - \kappa)$ process from $z$ to $\infty$. For $z, w \in \mathbb{C}$ the flow lines $\eta_w^L$ and $\eta_z^L$ almost surely merge, and $w$ comes before $z$ if $\eta_w^L$ merges into $\eta_z^L$ on its right side (equivalently, if $\eta_w^R$ merges into $\eta_z^R$ on its left side).

Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$ is the unique continuous, non-self-crossing and non-self-tracing path that visits the points of a deterministic countable dense set $(z_n)$ in this order. The path exists, does not depend on the choice of $(z_n)$ and is almost surely determined by $h$. For each fixed $z \in \mathbb{C}$, the flow lines $\eta_z^L$ and $\eta_z^R$ are the left and right sides of the outer boundary of the path stopped upon hitting $z$.

## Expansion

Break this definition into pages for:

1. **Interior flow lines of a whole-plane GFF.** The whole-plane GFF as a random distribution modulo a global additive constant in $2\pi\chi\mathbb{Z}$, and the coupling of a GFF defined modulo $2\pi\chi$ with its flow line from an interior point, which in the whole plane is a whole-plane $\mathrm{SLE}_\kappa(2 - \kappa)$ process.
2. **Interaction of flow lines.** Two flow lines cross at most once; whole-plane flow lines with the same angle almost surely merge and do not separate afterwards; the flow lines with a common angle from a countable dense set form a planar tree that determines the field.
3. **Chordal space-filling $\mathrm{SLE}_{\kappa'}(\rho_1; \rho_2)$.** In a Jordan domain it exists, does not depend on the countable dense set, and determines the field and is determined by it.
4. **The whole-plane curve.** Splice it from chordal space-filling curves: in the two regions cut out by the flow and dual flow lines from $0$ when $\kappa' \ge 8$, and in the countably many pockets they cut out when $\kappa' \in (4, 8)$. Prove that the result is continuous and transient: the preimage of every bounded set is bounded.

## Depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Schramm–Sheffield coupling of $\mathrm{SLE}_4$ as a GFF level line](../../percolation/schramm-loewner-evolution/sle-gff-coupling-level-lines.md)

## Sources

- B. Duplantier, J. Miller and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [doi:10.24033/ast.1149](https://doi.org/10.24033/ast.1149); read in arXiv:1409.7055v4: §1.4.1, pp. 24–26, for the definition (the authors credit the construction and its properties to Miller and Sheffield), footnote 4 on p. 26 for the splicing construction of the whole-plane curve, and Lemma 8.11, p. 144, for its transience.
- J. Miller and S. Sheffield, *Imaginary geometry IV: interior rays, whole-plane reversibility, and space-filling trees*, Probab. Theory Related Fields 169 (2017), 729–869, [doi:10.1007/s00440-017-0780-2](https://doi.org/10.1007/s00440-017-0780-2); read in arXiv:1302.4738v2: Theorem 1.1, p. 13 (interior flow lines); Theorem 1.7, p. 21, and Theorems 1.9 and 1.10, p. 26 (crossing, merging and the tree of flow lines); Theorem 1.16, p. 33, §1.2.3 and §4.3 (space-filling $\mathrm{SLE}_{\kappa'}$); §2.2, p. 46 (the whole-plane GFF modulo a global additive constant in $r\mathbb{Z}$).
