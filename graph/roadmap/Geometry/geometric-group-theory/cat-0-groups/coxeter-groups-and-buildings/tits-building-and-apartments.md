# Tits buildings and apartments

A Tits building $\Delta$ of finite Coxeter type $(W, S)$ is a simplicial complex covered by apartments isomorphic to the Coxeter complex $\Sigma_{\mathrm{Cox}}(W, S)$ such that any two simplices lie in a common apartment and any two apartments containing two given simplices are isomorphic via a map fixing both simplices pointwise.

Let $(W, S)$ be a Coxeter system with **$S$ finite** (rank $|S| < \infty$). Recall that the **Coxeter complex** $\Sigma_{\mathrm{Cox}}(W, S)$ is the simplicial complex of cosets of proper standard parabolic subgroups $w W_J$ ($w \in W, J \subsetneq S$), ordered by reverse inclusion — so its vertices are the maximal proper cosets $w W_{S \setminus \{s\}}$ ($s \in S$) and its maximal simplices (**chambers**) correspond to elements of $W$.

**Definition (Tits building — Abramenko–Brown, Definition 4.1).** A **building** of finite Coxeter type $(W, S)$ is a nonempty simplicial complex $\Delta$ equipped with a family $\mathcal{A}$ of subcomplexes called **apartments** satisfying:

- **(B0)** Every apartment $\Sigma \in \mathcal{A}$ is isomorphic as a simplicial complex to the Coxeter complex $\Sigma_{\mathrm{Cox}}(W, S)$.
- **(B1)** For any two simplices $A, B \in \Delta$, there exists an apartment $\Sigma \in \mathcal{A}$ containing both $A$ and $B$.
- **(B2)** If two apartments $\Sigma, \Sigma' \in \mathcal{A}$ both contain simplices $A$ and $B$, then there exists a simplicial isomorphism $\Sigma \xrightarrow{\sim} \Sigma'$ fixing $A$ and $B$ pointwise.

A building $\Delta$ is **thick** if every codimension-$1$ simplex (**panel**) is a face of at least three chambers, and **thin** if every panel lies in exactly two chambers (in which case $\Delta$ consists of a single apartment). Equivalently, in Tits' chamber-system formulation, a building is a chamber set $\operatorname{Ch}(\Delta)$ equipped with a **$W$-valued distance** $\delta$ from $\operatorname{Ch}(\Delta) \times \operatorname{Ch}(\Delta)$ to $W$ satisfying the Coxeter gallery axioms. Replacing each apartment by the Davis complex $\Sigma(W, S)$ (finite-dimensional since $S$ is finite) defines the **Davis realization** $|\Delta|_D$ (whose $\mathrm{CAT}(0)$ geometry is established in Moussong's theorem).

## Depends on

- [Strong exchange and deletion conditions for Coxeter groups](coxeter-strong-exchange-and-deletion-conditions.md)
- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)

## Proof depends on

None.

## Sources

- Jacques Tits, *Buildings of Spherical Type and Finite BN-Pairs*, Lecture Notes in Mathematics 386, Springer, 1974, [DOI 10.1007/978-3-540-38349-9](https://doi.org/10.1007/978-3-540-38349-9), Chapter 3.
- Peter Abramenko and Kenneth S. Brown, *Buildings: Theory and Applications*, Graduate Texts in Mathematics 248, Springer, 2008, [DOI 10.1007/978-0-387-78835-7](https://doi.org/10.1007/978-0-387-78835-7), Chapter 4 (Definition 4.1) and Chapter 12.
- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), Chapter 18, Theorem 18.3.1.
