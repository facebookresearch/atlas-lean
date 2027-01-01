# Serre classes on a spectral sequence diagonal

Let $\mathcal C$ be a Serre class of abelian groups: it contains zero and is closed under subgroups, quotients and extensions. Let $D_\bullet$ be a chain complex of abelian groups with an increasing filtration by subcomplexes $F_sD_\bullet$ indexed by the integers. Assume the first-quadrant conditions

$$
F_{-1}D_\bullet=0,\qquad
\bigcup_s F_sD_\bullet=D_\bullet,\qquad
H_j(F_sD_\bullet/F_{s-1}D_\bullet)=0\quad\text{for }j<s.
$$

Write $E^r_{s,t}$ for the associated homological spectral sequence, with $E^1_{s,t}=H_{s+t}(F_sD_\bullet/F_{s-1}D_\bullet)$ and differential of bidegree $(-r,r-1)$ on page $r$. For each integer $n\ge 0$, membership in $\mathcal C$ on just one diagonal suffices:

$$
\bigl(E^2_{s,n-s}\in\mathcal C\text{ for every }0\le s\le n\bigr)
\quad\Longrightarrow\quad H_n(D_\bullet)\in\mathcal C.
$$

## Expansion

Isolate first-quadrant convergence without assuming that the filtration on chains is degreewise bounded. Compare the [degreewise bounded case](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md). Separate the Serre class criterion for a finite filtration of the abutment.

## Depends on

- [Serre classes of objects](../../../../CategoryTheory/additive-and-abelian-categories/subobjects-images-and-serre-subcategories/serre-classes-of-objects/statement.md)
- [Chain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/chain-complex.md)
- [Homology of a chain complex](../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Filtered complexes](../../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-complexes.md)
- [Associated graded complex](../../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/graded-complex.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Page cycles](../../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/page-cycles.md)
- [Page relations](../../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/page-relations.md)

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf), MIT lecture notes, August 27, 2021, Lecture 68, Definition 68.1, p. 234, and the filtration and spectral sequence criteria following Lemma 68.6, p. 236; Lecture 61, Theorem 61.1, Definition 61.2, Theorem 61.3 and the direct construction, pp. 203–206, for the indexing, hypotheses and convergence.
