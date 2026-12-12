# Jordan–Hölder theorem

Let $G$ be a finite group with two composition series

$$
1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots \trianglelefteq s_m = G \quad\text{and}\quad 1 = t_0 \trianglelefteq t_1 \trianglelefteq \cdots \trianglelefteq t_n = G.
$$

Then $m = n$, and there is a permutation $\sigma$ of $\{0, \ldots, m - 1\}$ with $s_{i+1}/s_i \cong t_{\sigma(i)+1}/t_{\sigma(i)}$ for every $i$. So the composition factors of $G$, counted with multiplicity, do not depend on the composition series.

The same conclusion holds for any group that has a finite composition series.

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphisms between corresponding factors

- [Finite composition series](../../orders-and-spectra/recognition-of-alternating-groups-by-spectrum/is-composition-series.md), for composition series
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the factors $s_{i+1}/s_i$

## Proof depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md), for the product $G_1 H_1$ of two distinct maximal normal subgroups, which is all of $G$
- [Every finite group has a composition series](every-finite-group-has-a-composition-series.md), for a composition series of $G_1 \cap H_1$, used in the induction
- [Second isomorphism theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md), for the isomorphisms $G/G_1 \cong H_1/(G_1 \cap H_1)$ and $G/H_1 \cong G_1/(G_1 \cap H_1)$, with induction on $|G|$
- [Schreier refinement theorem](schreier-refinement-theorem.md), for the general case: refine the two composition series to equivalent series

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 6.2 and its proof, pp. 88–89, and Remark 6.3(a), p. 89 (groups with a finite composition series).
- R. Gardner, *Modern Algebra*, lecture slides for Section II.8, Normal and Subnormal Series: Proofs of Theorems (February 1, 2018), <http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf>, numbered after Section II.8 of T. W. Hungerford, *Algebra*, Theorem II.8.11 (a second proof, from Schreier's theorem and Lemma II.8.8).
