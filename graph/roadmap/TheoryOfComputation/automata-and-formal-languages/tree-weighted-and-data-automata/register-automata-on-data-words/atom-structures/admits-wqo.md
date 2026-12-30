# Atom structures admitting a well-quasi-order

Let $M$ be a relational structure on a set $D$ of atoms. For a finite set $X$ of labels, an $X$-labelled finite substructure consists of a finite subset $B \subseteq D$ with the induced relations and a function $\ell : B \to X$.

The structure $M$ *admits a well-quasi-order* if for every finite $X$ and every infinite sequence $(B_i,\ell_i)_{i \in \mathbb N}$ of such substructures there are indices $i < j$ and an automorphism $g$ of $M$ such that

$$
g(B_i) \subseteq B_j \quad\text{and}\quad \ell_j(g(b)) = \ell_i(b) \quad\text{for every } b \in B_i.
$$

The embedding must be the restriction of a permutation of $D$ preserving and reflecting every relation of $M$. Empty subsets are allowed; if $X$ is empty, only the empty subset can be labelled.

## Sources

- B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies Deterministic, for Data Languages* (FoSSaCS 2021), §4.
