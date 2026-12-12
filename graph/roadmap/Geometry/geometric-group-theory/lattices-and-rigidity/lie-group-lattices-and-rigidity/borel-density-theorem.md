# Borel density theorem

Every lattice in a connected semisimple real algebraic group with no compact factors is Zariski dense.

**Theorem (Borel Density Theorem, 1960; Furstenberg, 1976).** Let $G$ be a connected semisimple real algebraic Lie group having no nontrivial compact normal subgroups (no compact factors), and let $\Gamma \le G$ be a lattice. Then $\Gamma$ is Zariski dense in $G$: every polynomial function on $G$ vanishing on $\Gamma$ vanishes on all of $G$.

**Proof outline (Furstenberg, 1976).** Let $H = \overline{\Gamma}^{\mathrm{Zar}} \le G$ be the Zariski closure of $\Gamma$. By Chevalley's theorem, there is a rational representation $\rho : G \to \mathrm{GL}(V)$ and a $1$-dimensional subspace $L \subseteq V$ whose stabilizer in $G$ is $H$, giving a $G$-equivariant embedding $G / H \hookrightarrow \mathbb{P}(V)$ sending $eH \mapsto [L]$. Because $G / \Gamma$ has finite $G$-invariant probability measure, pushing this measure forward along $G / \Gamma \to G / H \hookrightarrow \mathbb{P}(V)$ yields a $G$-invariant Borel probability measure $\nu$ on $\mathbb{P}(V)$ supported on the orbit $G \cdot [L]$. By Furstenberg's lemma on projective measures, the stabilizer in $\mathrm{PGL}(V)$ of a Borel probability measure on $\mathbb{P}(V)$ has compact image modulo the kernel fixing the support; since $G$ has no nontrivial compact factors, $G$ acts trivially on $\operatorname{supp}(\nu) \ni [L]$. Thus $G$ fixes $[L]$, meaning $G = H = \overline{\Gamma}^{\mathrm{Zar}}$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)

## Sources

- Armand Borel, *Density properties for certain subgroups of semi-simple groups without compact components*, Annals of Mathematics 72 (1960), 179–188, [DOI 10.2307/1970150](https://doi.org/10.2307/1970150).
- Harry Furstenberg, *A note on Borel's density theorem*, Proceedings of the American Mathematical Society 55 (1976), 209–212, [DOI 10.1090/S0002-9939-1976-0422497-X](https://doi.org/10.1090/S0002-9939-1976-0422497-X).
- Robert J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics 81, Birkhäuser, 1984, [DOI 10.1007/978-1-4684-9488-4](https://doi.org/10.1007/978-1-4684-9488-4), Chapter 3, Theorem 3.2.5.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 4, Corollary 4.5.6.
