# Diagram group of a string rewriting system

Let $\mathcal P=\langle\Sigma\mid R\rangle$, where $\Sigma$ is an alphabet and $R$ is a set of rules $\ell\to r$ between nonempty finite words over $\Sigma$. A diagram over $\mathcal P$ is built from single directed edges labeled by letters of $\Sigma$ and elementary cells whose directed top and bottom paths read $\ell$ and $r$ for a rule $\ell\to r$. The two paths of a cell have the same initial and terminal vertices. Diagrams are taken up to planar isotopy preserving the labels and boundary paths. The allowed constructions are horizontal juxtaposition, which joins the end of one diagram to the start of the next; vertical stacking, which identifies a bottom path with the next top path when their labels agree letter for letter; and horizontal reflection, which interchanges top and bottom. A dipole is a pair of cells for the same rule in opposite orientations for which the bottom path of the upper cell is the top path of the lower cell. Removing it deletes both cells and identifies their outer paths edge for edge. A diagram is reduced if it contains no dipole. For a nonempty finite word $w$ over $\Sigma$, the group $DG(\mathcal P,w)$ consists of the reduced diagrams with both boundary paths labeled $w$. Its product is vertical stacking followed by dipole removal to the unique reduced form. Its identity is the path labeled $w$ with no cells, and inversion interchanges top and bottom by reflection.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)

## Proof depends on

None.

## Sources

- G. Golan-Polak and M. Sapir, "On closed subgroups of the R. Thompson group F", Israel Journal of Mathematics 267 (2025), 35–84, doi:10.1007/s11856-024-2692-z; arXiv:2105.00531v1, Definitions 2.1 and 2.2.
