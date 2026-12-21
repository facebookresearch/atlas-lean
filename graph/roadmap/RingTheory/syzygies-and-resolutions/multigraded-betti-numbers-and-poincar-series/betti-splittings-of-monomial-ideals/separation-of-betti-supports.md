# Disjoint Betti supports in each homological degree suffice for splitting

Let $J$ and $K$ be monomial ideals in $R=k[x_1,\ldots,x_n]$ over a field $k$, and put $I=J+K$. Assume that the minimal monomial generating set of $I$ is precisely the disjoint union of those of $J$ and $K$. Choose the grading by total degree or the standard multigrading by exponent vectors. Write $\beta_{i,j}(M)$ for the dimension over $k$ of the internal degree-$j$ part of $\operatorname{Tor}_i^R(k,M)$, using $k=R/(x_1,\ldots,x_n)$.

Suppose that for every $i\ge0$ and every $j$ in the chosen grading,

$$\beta_{i,j}(J\cap K)>0\quad\Longrightarrow\quad
\beta_{i,j}(J)=0\ \text{and}\ \beta_{i,j}(K)=0.$$

Under this hypothesis the partition gives a Betti splitting. In other words, the Betti numbers of the ideal $I$ satisfy

$$\beta_{i,j}(I)=\beta_{i,j}(J)+\beta_{i,j}(K)+\beta_{i-1,j}(J\cap K)$$

for every $i\ge0$ and $j$, with the last term interpreted as zero for $i=0$. The support test compares the **same** $i$ and $j$ in all three ideals. The index shift occurs in the conclusion, not in the hypothesis.

## Depends on

- [A Betti splitting is detected by Tor and by the mapping cone](vanishing-on-tor-and-the-minimal-cone.md), for the definition of a Betti splitting for a generator partition.
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md), for the monomial ideals.
- [Augmentation of the polynomial ring](../multigraded-betti-numbers-after-residue-field-ba/zero-eval.md), for the residue field.
- [Multigraded Betti number](../multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md), for the homological and internal indices.

## Proof depends on

- [A Betti splitting is detected by Tor and by the mapping cone](vanishing-on-tor-and-the-minimal-cone.md), for the vanishing criterion on the maps induced by the signed inclusion.
- [Degree pieces of the base-changed resolution](../multigraded-betti-numbers-after-residue-field-ba/base-changed-degree-piece.md), for restricting the calculation to one internal degree.
- Francisco–Hà–Van Tuyl, proof of Theorem 2.3, p. 4: for each degree piece the source or target of the Tor map vanishes, as detected by its dimension over $k$.

## Expansion

Formalize the sufficient condition of Theorem 2.3 (arXiv:0807.2185v1, p. 4) degree by degree. Keep the quantifier over homological indices as well as internal degrees; the theorem asserts an implication, not a converse.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://doi.org/10.1090/S0002-9939-09-09929-8), *Proceedings of the American Mathematical Society* **137** (2009), no. 10, 3271–3282. Locators in the authors’ [arXiv:0807.2185v1](https://arxiv.org/pdf/0807.2185v1): Definition 1.1, p. 2; the two gradings at the start of §2, pp. 2–3; Theorem 2.3 and its proof, p. 4.
