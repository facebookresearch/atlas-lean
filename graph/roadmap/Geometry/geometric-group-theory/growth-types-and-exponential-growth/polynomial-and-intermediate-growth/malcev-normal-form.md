# Mal’cev normal form with finite cyclic factors

Every finitely generated nilpotent group $G$ admits a lower central Mal’cev basis. Fix any such basis, with $m_i$ lifts $a_{ij}$ of cyclic generators in layer $\gamma_i/\gamma_{i+1}$ for each $1\le i\le c$, where $\gamma_1=G$, $\gamma_{i+1}=[G,\gamma_i]$ and $c$ is the nilpotency class.

Each $g\in G$ has a unique tuple of integer coordinates $(u_{ij})$ satisfying

$$
g=\prod_{i=1}^{c}\left(\prod_{j=1}^{m_i}a_{ij}^{u_{ij}}\right)
$$

and the following restrictions. Both products run in increasing index order. If the image of $a_{ij}$ in $\gamma_i/\gamma_{i+1}$ has finite order $e_{ij}$, then $0\le u_{ij}<e_{ij}$; otherwise $u_{ij}$ is unrestricted. The empty tuple gives the empty product $1$ for the trivial group.

## Depends on

- [A Mal’cev basis adapted to the lower central series](lower-central-malcev-basis.md)

## Proof depends on

- [Lower central quotients of finitely generated nilpotent groups](lower-central-quotients.md)
- [Structure of finitely generated abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md)
- [The upper and lower central series have the same length](../../../../GroupTheory/commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/the-upper-and-lower-central-series-of-a-nilpotent-group-have-the-same-length.md)

## Sources

- J. Macdonald, A. Myasnikov, A. Nikolaev and S. Vassileva, [*Logspace and compressed-word computations in nilpotent groups*](https://arxiv.org/pdf/1503.03888v3), arXiv:1503.03888v3 (2021), §2.1, construction following (1) and uniqueness of coordinates, pp. 7–8. The [arXiv listing](https://arxiv.org/abs/1503.03888v3) reports acceptance in *Transactions of the AMS* (read 19 December 2026).
- C. Druţu and M. Kapovich, [*Geometric Group Theory*](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf), AMS Colloquium Publications (2018), authors’ September 2017 final version, Definition 13.14, p. 468, and Proposition 14.25, pp. 510–511 (existence of the representation).
