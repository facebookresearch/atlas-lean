# The relative roots form a root system

Let $k$ be a field, let $\mathbf{G}$ be a connected reductive group over $k$ with [derived group](../commutators-and-engel-conditions/commutator-subgroup.md) $\mathcal{D}\mathbf{G}$, let $S$ be a maximal $k$-split torus of $\mathbf{G}$, let ${}_k\Phi$ be the set of [relative roots](relative-roots.md) of $\mathbf{G}$ with respect to $S$, and let $(\ ,\ )$ be an [admissible](relative-weyl-group.md) scalar product on $X^*(S)\otimes\mathbb{R}$. Then

$$
\frac{2(a, c)}{(a, a)}\in\mathbb{Z}\qquad\text{for all }a\in{}_k\Phi\text{ and }c\in X^*(S).
$$

Moreover, ${}_k\Phi$ is a root system in $(X^*(S), N)$, where $N$ is the set of characters of $S$ that are trivial on $S\cap\mathcal{D}\mathbf{G}$.

## Depends on

- [Commutator subgroup of a group](../commutators-and-engel-conditions/commutator-subgroup.md)
- [Relative roots](relative-roots.md)
- [Relative Weyl group](relative-weyl-group.md)

## Proof depends on

None.

## Expansion

- Define reductive algebraic groups over $k$ (Borel and Tits, 0.7, p. 59).
- Define $k$-split tori (Borel and Tits, 1.1, p. 60).
- Define the character group $X^*(S)$ of a torus $S$ (Borel and Tits, 0.5, p. 58).
- Define the $k$-rank of an algebraic group (Borel and Tits, 4.23, p. 93).
- Define a root system in a pair $(M, N)$ of a free module of finite type $M$ over $\mathbb{Z}$ and a submodule $N$ (Borel and Tits, 2.1, p. 62).
- Prove that restriction from $S$ to $S' = (S\cap\mathcal{D}\mathbf{G})^\circ$ maps ${}_k\Phi(\mathbf{G})$ bijectively onto ${}_k\Phi(\mathcal{D}\mathbf{G})$ (stated without proof in Borel and Tits, proof of Corollary 5.8, p. 98).
- Prove that the rank of ${}_k\Phi(\mathcal{D}\mathbf{G})$ equals the $k$-rank of $\mathcal{D}\mathbf{G}$ (Borel and Tits, Theorem 5.3).
- Prove that ${}_kW$ leaves ${}_k\Phi$ stable (stated without proof in Borel and Tits, 5.1, p. 95).
- Prove that for every $a\in{}_k\Phi$ the [reflection](../../LinearAlgebra/linear-maps-and-duality/linear-reflections/reflections/reflection.md) $r_a$ in the hyperplane orthogonal to $a$ lies in ${}_kW$ (Borel and Tits, Theorem 5.3).
- Prove that if $\psi\subseteq{}_k\Phi$ contains every rational multiple of each of its elements that lies in ${}_k\Phi$, and $w\in{}_kW$ is a product of reflections $r_a$ with $a\in\psi$, then $w(c)-c$ is an integral linear combination of elements of $\psi$ for every $c\in X^*(S)$ (Borel and Tits, Proposition 5.7).

## Sources

- A. Borel and J. Tits, "Groupes réductifs", Publ. Math. IHÉS 27 (1965), 55–150, <http://www.numdam.org/item?id=PMIHES_1965__27__55_0>, Corollary 5.8 and its proof, p. 98.
