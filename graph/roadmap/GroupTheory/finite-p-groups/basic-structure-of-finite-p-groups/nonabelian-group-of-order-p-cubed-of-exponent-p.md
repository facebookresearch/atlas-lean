# A nonabelian group of order p³ of exponent p is (C_p × C_p) ⋊ C_p

Let $p$ be an odd prime and $G$ a nonabelian group of order $p^3$ in which every element other than $1$ has order $p$. Then $G$ is isomorphic to the semidirect product $(C_p \times C_p) \rtimes C_p$ with presentation $\langle a, b, c \mid a^p = b^p = c^p = 1,\ cac^{-1} = ab,\ ab = ba,\ bc = cb \rangle$.

The source's proof: $G$ has a normal subgroup $N$ of order $p^2$, which is $C_p \times C_p$ since it has exponent $p$, and a subgroup $Q$ of order $p$ with $Q \cap N = 1$, so $G = N \rtimes Q$. The Sylow $p$-subgroups of $\operatorname{Aut}(N) \cong \mathrm{GL}_2(\mathbb{F}_p)$, of order $(p^2 - 1)(p^2 - p)$, have order $p$ and are conjugate, so the nontrivial homomorphisms $Q \to \operatorname{Aut}(N)$ give isomorphic groups.

## Depends on

- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)

## Proof depends on

- [A group of order pⁿ has a normal subgroup of order pᵐ for each m ≤ n](a-group-of-order-p-to-the-n-has-a-normal-subgroup-of-order-p-to-the-m-for-each-m-at-most-n.md), for a normal subgroup of order $p^2$
- [A group with a normal subgroup and a complement is a semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), to write $G$ as a semidirect product of a normal subgroup of order $p^2$ and a complement of order $p$
- [Semidirect products by a finite cyclic group with conjugate images are isomorphic](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-products-by-a-finite-cyclic-group-with-conjugate-images-are-isomorphic.md), to identify the semidirect products for different actions
- [Sylow p-subgroups are conjugate](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroups-are-conjugate.md), for the conjugacy of the subgroups of order $p$ of $\operatorname{Aut}(C_p \times C_p) \cong \mathrm{GL}_2(\mathbb{F}_p)$
- [Upper unitriangular matrices form a Sylow p-subgroup of GL_n(F_p)](../../sylow-and-hall-subgroups/applications-of-the-sylow-theorems/unitriangular-matrices-form-a-sylow-subgroup-of-gl-n-over-f-p.md), for the Sylow $p$-subgroups of $\mathrm{GL}_2(\mathbb{F}_p)$, of order $p$

## Sources

- J. S. Milne, *Group Theory*, version 4.00 (June 23, 2021), course notes, <https://www.jmilne.org/math/CourseNotes/gt.html>; read in a copy of that version: paragraph 3.15 (the group and its presentation), Lemma 3.19, and §5, paragraph 5.17, first case, with Corollary 4.17.
