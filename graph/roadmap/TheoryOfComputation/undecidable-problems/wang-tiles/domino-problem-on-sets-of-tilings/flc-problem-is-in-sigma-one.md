# The finite-local-complexity problem is in $\Sigma^0_1$

**Lemma.** The set of finite rational-coordinate polygon shapesets whose purely geometric subshifts have finite local
complexity belongs to $\Sigma^0_1$; equivalently, finite local complexity has a semidecision procedure.

For each of the finitely many side directions of the input polygons, search for a finite obstruction to tiling one of the
two corresponding half-planes. Existence of a tiling of a half-plane is a $\Pi^0_1$ property by compactness. The searches
halt for every direction exactly when no direction supports two independently tileable half-planes, which is exactly when
the purely geometric subshift has finite local complexity.

## Depends on

- [The finite-local-complexity decision problem for polygon tilings](finite-local-complexity-decision-problem.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [Polygon tilings have finite local complexity exactly when they have no shear line](polygon-tilings-have-flc-iff-no-shear-line.md)

## Expansion

This page becomes ready once:

- A page states the effective compactness argument used in Lemma 23, including why failure of a rational-polygon shapeset to tile a half-plane has a finite decidable witness (proof prerequisite; not yet stated).

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Lemma 23 and its proof, with the numbering of that version.
