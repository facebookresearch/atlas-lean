# Davis complex of a Coxeter system

The Davis complex $\Sigma(W, S)$ of a finitely generated Coxeter system $(W, S)$ is the geometric realization of the poset of cosets of finite (spherical) special subgroups $w W_T$ ($T \subseteq S$ with $|W_T| < \infty$), naturally tiled by copies of the compact fundamental chamber $K$ and admitting a canonical piecewise Euclidean Moussong metric.

Let $(W, S)$ be a Coxeter system with $S$ finite. A subset $T \subseteq S$ is **spherical** if the special subgroup $W_T = \langle T \rangle \le W$ is finite; write $\mathcal{S}$ for the poset of all spherical subsets $T \subseteq S$ ordered by inclusion (note $\emptyset \in \mathcal{S}$ with $W_\emptyset = \{1\}$, and $\{s\} \in \mathcal{S}$ for every $s \in S$). The **nerve** $L(W, S)$ is the finite abstract simplicial complex of nonempty spherical subsets $T \in \mathcal{S} \setminus \{\emptyset\}$.

**Definition (Davis complex and Moussong cell structure).**

1. The **fundamental chamber** $K = |\mathcal{S}|$ is the cone on the barycentric subdivision of the nerve $L(W, S)$, with **mirrors** $K_s = |\{T \in \mathcal{S} : s \in T\}|$ for each $s \in S$.
2. The **Davis complex** $\Sigma(W, S)$ is the geometric realization of the poset $W \mathcal{S} = \{w W_T : w \in W,\; T \in \mathcal{S}\}$ ordered by inclusion; equivalently,

    $$
    \Sigma(W, S) = (W \times K) / {\sim},
    $$

    where $(w, x) \sim (w', x')$ if and only if $x = x'$ and $w^{-1} w' \in W_{S(x)}$ for $S(x) = \{s \in S : x \in K_s\}$.
3. Each finite special subgroup $W_T$ ($T \in \mathcal{S}$) acts orthogonally on $\mathbb{R}^{|T|}$ as a finite reflection group, and the **Coxeter cell** of $W_T$ is the convex hull of the $W_T$-orbit of the point of the simplicial chamber of $W_T$ in $\mathbb{R}^{|T|}$ at distance $1/2$ from the reflecting hyperplane of each $t \in T$ (a Euclidean polytope with unit edges whose $1$-skeleton is the Cayley graph of $W_T$); gluing these Euclidean Coxeter cells along their faces endows $\Sigma(W, S)$ with its canonical **Moussong piecewise Euclidean metric**.

When $(W, S)$ is right-angled ($m_{st} \in \{2, \infty\}$ for all $s \ne t$), every Coxeter cell is a Euclidean unit cube $[0, 1]^{|T|}$, so $\Sigma(W, S)$ is a metric cube complex.

## Depends on

- [Strong exchange and deletion conditions for Coxeter groups](coxeter-strong-exchange-and-deletion-conditions.md)
- [Matsumoto–Tits word theorem for Coxeter groups](matsumoto-tits-word-theorem-coxeter-groups.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), Chapter 7 (Sections 7.2–7.3).
- Peter Abramenko and Kenneth S. Brown, *Buildings: Theory and Applications*, Graduate Texts in Mathematics 248, Springer, 2008, [DOI 10.1007/978-0-387-78835-7](https://doi.org/10.1007/978-0-387-78835-7), Chapter 12 (Section 12.1).
