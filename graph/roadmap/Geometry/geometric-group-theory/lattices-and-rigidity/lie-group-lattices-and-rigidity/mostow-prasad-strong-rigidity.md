# Mostow–Prasad strong rigidity theorem

If $\Gamma_1 \le G_1$ and $\Gamma_2 \le G_2$ are irreducible lattices in connected center-free semisimple real Lie groups with no compact factors and $G_1 \not\cong \mathrm{PSL}_2(\mathbb{R})$, then every group isomorphism $\Gamma_1 \cong \Gamma_2$ extends uniquely to a Lie group isomorphism $G_1 \cong G_2$.

**Theorem (Mostow, 1973; Prasad, 1973; Margulis, 1975).** Let $G_1$ and $G_2$ be connected, center-free semisimple Lie groups with no nontrivial compact factors, and let $\Gamma_1 \le G_1$ and $\Gamma_2 \le G_2$ be **irreducible** lattices. Assume that $G_1 \not\cong \mathrm{PSL}_2(\mathbb{R})$. Then every group isomorphism $\varphi : \Gamma_1 \xrightarrow{\sim} \Gamma_2$ extends to a **unique** Lie group isomorphism $\Phi : G_1 \xrightarrow{\sim} G_2$ with $\Phi|_{\Gamma_1} = \varphi$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Borel density theorem](borel-density-theorem.md)
- [Mostow rigidity, algebraic form](../../../../Geometry/metric-geometry/hyperbolic-geometry/mostow-rigidity-theorem/mostow-rigidity.md)
- [Ambient dimension of cocompact real-hyperbolic lattices](ambient-dimension-of-cocompact-real-hyperbolic-lattices.md)
- [Equivariant quasi-isometry for cocompact lattices in hyperbolic 3-space](equivariant-quasi-isometry-for-cocompact-hyperbolic-3-lattices.md)

## Expansion

Decompose the proof into four major stages:

1. **Pseudo-isometry / quasi-isometry lift**: lifting the homotopy equivalence $M_1 \simeq M_2$ (with cusp truncation in the nonuniform rank-$1$ case; Prasad 1973) to a $\varphi$-equivariant quasi-isometry $\tilde{f} : X_1 \to X_2$ between the symmetric spaces $X_i = G_i / K_i$.
2. **Boundary extension to the Furstenberg / visual boundary**: extending $\tilde{f}$ to a $\varphi$-equivariant homeomorphism $\partial \tilde{f} : \partial X_1 \to \partial X_2$ (a quasiconformal map on $S^{n-1} = \partial \mathbb{H}^n$ in the rank-$1$ hyperbolic case, or a Tits-building isomorphism at infinity in the higher-rank cocompact case; Mostow 1973).
3. **Ergodicity and conformal / algebraic rigidity**: using ergodicity of $\Gamma_1$ on the boundary (via Moore's ergodicity theorem) and Rademacher's differentiability theorem (rank $1$) or the Fundamental Theorem of Projective Geometry / Tits' building rigidity (higher rank) to show $\partial \tilde{f}$ is induced by a Lie group isomorphism $\Phi : G_1 \xrightarrow{\sim} G_2$.
4. **Higher-rank nonuniform lattices via superrigidity (Margulis 1991, Ch. VII)**: for nonuniform irreducible lattices with $\operatorname{rank}_{\mathbb{R}}(G_1) \ge 2$, extending $\varphi$ and $\varphi^{-1}$ directly from Margulis's superrigidity theorem, with uniqueness following from Borel density.

In the cocompact real-hyperbolic case, first recover the ambient dimension from the lattice isomorphism. In dimension three, use the isomorphism to obtain an equivariant quasi-isometry of hyperbolic space (Morris, §15.2, p. 310, dimension claim and equation (15.2.1)). Continue with boundary extension and conformal rigidity, treat the nonuniform real-hyperbolic, other rank-one, and higher-rank cases, and use Borel density for uniqueness.

## Sources

- G. D. Mostow, *Strong Rigidity of Locally Symmetric Spaces*, Annals of Mathematics Studies 78, Princeton University Press, 1973, [publisher catalog](https://press.princeton.edu/books/paperback/9780691081366/strong-rigidity-of-locally-symmetric-spaces).
- Gopal Prasad, *Strong rigidity of $\mathbb{Q}$-rank $1$ lattices*, Inventiones Mathematicae 21 (1973), 255–286, [DOI 10.1007/BF01418789](https://doi.org/10.1007/BF01418789).
- G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 17, Springer, 1991, [DOI 10.1007/978-3-642-51445-6](https://doi.org/10.1007/978-3-642-51445-6), Chapter VII, Theorem 7.1.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 15, Theorem 15.1.2.
