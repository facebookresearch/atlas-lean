# Majorana stellar representation of spin states

**Theorem.** For $n = 2j \ge 1$, every pure spin-$j$ state, up to a nonzero scalar, corresponds to a unique unordered collection of $n$ points of the Riemann sphere counted with multiplicity, and the correspondence intertwines the action of $SU(2)$ on states with the action of rotations on the sphere.

Setting. Realize the spin-$j$ representation as $V_n = \mathrm{Sym}^n(\mathbb{C}^2)$, the space of homogeneous polynomials $P(u, v)$ of degree $n$ in two variables, with $SU(2)$ acting by $(g \cdot P)(u, v) = P(g^{-1}(u, v))$; $V_n$ is the irreducible representation of dimension $n + 1$. Let $\mathrm{Sym}^n(\mathbb{CP}^1)$ be the set of unordered $n$-tuples of points of $\mathbb{CP}^1$ with repetition. Define

$$
\Phi : \mathbb{P}(V_n) \to \mathrm{Sym}^n(\mathbb{CP}^1), \qquad [P] \mapsto \text{the zeros } [u : v] \text{ of } P, \text{ with multiplicity}.
$$

1. $\Phi$ is a bijection.
2. $\Phi(g \cdot [P]) = g \cdot \Phi([P])$ for $g \in SU(2)$, where $SU(2)$ acts on $\mathbb{CP}^1$ by Möbius transformations, that is, by rotations of the sphere through $SU(2) \to SO(3)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A nonzero binary form factors, by the fundamental theorem of algebra applied to $P(u, 1)$, as a product of $n$ linear forms $\beta_k u - \alpha_k v$, unique up to order and nonzero scalar factors; the zero of each factor is the point $[\alpha_k : \beta_k]$, and factors of $v$ give zeros at $[1 : 0]$. Equivariance holds because $g$ permutes linear factors. For $j = \tfrac12$ this is the Bloch-sphere description of a qubit state. Majorana's "stars" are often taken as the antipodes of these zeros, or defined after identifying $V_n$ with polynomials in $\zeta$ weighted by binomial coefficients; these conventions differ by a fixed rotation or reflection and give the same theorem. The stellar picture is the one used for higher spin in quantum foundations, for instance to describe spin coherent states (all $n$ points equal).

## Sources

- E. Majorana, "Atomi orientati in campo magnetico variabile", Il Nuovo Cimento 9 (1932), 43–50. https://doi.org/10.1007/BF02960953
- H. Bacry, "Orbits of the rotation group on spin states", Journal of Mathematical Physics 15 (1974), 1686–1688. https://doi.org/10.1063/1.1666525
- M. R. Dennis, "Canonical representation of spherical functions: Sylvester's theorem, Maxwell's multipoles and Majorana's sphere", Journal of Physics A 37 (2004), 9487–9500; arXiv:math-ph/0408046v1, eq. (2.9) and Section 3, eq. (3.1) (the $2j$ roots of the Majorana polynomial as points of the sphere, which rotate rigidly when the state is rotated). https://doi.org/10.1088/0305-4470/37/40/011
