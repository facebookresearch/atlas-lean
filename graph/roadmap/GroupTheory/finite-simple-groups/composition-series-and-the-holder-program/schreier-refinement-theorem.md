# Schreier refinement theorem

Let $G$ be a group. A *subnormal series* of $G$ is a chain of subgroups $G = G_0 \supseteq G_1 \supseteq \cdots \supseteq G_n = 1$ in which each $G_{i+1}$ is normal in $G_i$; repetitions $G_i = G_{i+1}$ are allowed, and the *factors* are the quotients $G_i / G_{i+1}$. A *refinement* of such a series is a subnormal series that contains every $G_i$ among its terms. Two subnormal series are *equivalent* if there is a bijection between their nontrivial factors under which corresponding factors are isomorphic; trivial factors, from repeated terms, are ignored.

Then any two subnormal series of $G$ have refinements that are equivalent to each other. The same holds with normal series, in which every term is normal in $G$, and normal refinements.

Not part of the statement: the usual proof inserts the subgroups $G_{i+1}(G_i \cap H_j)$ and $H_{j+1}(G_i \cap H_j)$ and gives refinements of the same length $nm$ whose factors, trivial ones included, correspond bijectively. A composition series has no refinements other than those obtained by repeating terms, which only add trivial factors; so for two composition series the theorem gives the Jordan–Hölder theorem.

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for equivalence of series

- [Normal subgroup](../../group-basics/normal-subgroup.md), for subnormal and normal series
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the factors

## Proof depends on

- [Zassenhaus butterfly lemma](zassenhaus-butterfly-lemma.md), to compare the factors $G_{i+1}(G_i \cap H_j) / G_{i+1}(G_i \cap H_{j+1})$ and $H_{j+1}(G_i \cap H_j) / H_{j+1}(G_{i+1} \cap H_j)$ of the two refinements obtained by inserting these subgroups

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Subnormal Series", p. 87 (subnormal and normal series, their factors and refinements).
- R. Gardner, *Modern Algebra*, lecture slides for Section II.8, Normal and Subnormal Series: Proofs of Theorems (February 1, 2018), <http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf>, numbered after Section II.8 of T. W. Hungerford, *Algebra*, Lemma II.8.8 and its proof (equivalence compares the nontrivial factors), and Theorem II.8.10 (Schreier's Theorem).
