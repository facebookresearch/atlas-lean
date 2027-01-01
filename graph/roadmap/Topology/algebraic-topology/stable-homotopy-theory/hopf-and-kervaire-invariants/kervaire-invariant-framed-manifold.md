# Kervaire–Arf invariant of a framed manifold

For a closed stably framed smooth $(4k + 2)$-manifold $(M, \varphi)$ ($k \ge 0$), the Kervaire invariant $\Phi(M, \varphi) \in \mathbb{Z}/2$ is the Arf invariant of the quadratic refinement on $H^{2k+1}(M; \mathbb{F}_2)$ of the mod-$2$ intersection pairing, inducing $\Phi \colon \Omega_{4k+2}^{\mathrm{fr}} \cong \pi_{4k+2}^s \to \mathbb{Z}/2$.

Let $k \ge 0$ and let $(M, \varphi)$ be a closed smooth $(4k + 2)$-dimensional manifold with a stable framing $\varphi$. By Poincaré duality over $\mathbb{F}_2$, the cup-product pairing

$$
\langle x, y \rangle = \langle x \smile y, [M] \rangle \in \mathbb{F}_2, \qquad x, y \in H^{2k+1}(M; \mathbb{F}_2),
$$

is a nondegenerate symmetric bilinear form on the finite-dimensional $\mathbb{F}_2$-vector space $V = H^{2k+1}(M; \mathbb{F}_2)$. Because $M$ is stably framed, all its Wu classes $v_i(M)$ ($i > 0$) vanish, so $\langle x, x \rangle = \langle \operatorname{Sq}^{2k+1}(x), [M] \rangle = \langle v_{2k+1}(M) \smile x, [M] \rangle = 0$ and the pairing is symplectic.

Specifically, embed $M \hookrightarrow \mathbb{R}^{4k+2+N}$ ($N \gg 0$) with normal framing $\varphi$ and Pontryagin–Thom collapse map $c \colon S^{4k+2+N} \to \operatorname{Th}(\nu) \simeq \Sigma^N M_+$. For each $x \in H^{2k+1}(M; \mathbb{F}_2)$, represent $x$ by a map $h_x \colon M \to K(\mathbb{F}_2, 2k+1)$ (pulling back the fundamental class $\iota_{2k+1}$) and form the composite $f_x = (\Sigma^N h_x) \circ c \colon S^{4k+2+N} \to \Sigma^N K(\mathbb{F}_2, 2k+1)$. Then $f_x^*(\Sigma^N \iota_{2k+1}) = 0$ (since $2k + 1 < 4k + 2$) and $\operatorname{Sq}^{2k+2}(\Sigma^N \iota_{2k+1}) = \Sigma^N \operatorname{Sq}^{2k+2}(\iota_{2k+1}) = 0$ by the instability axiom ($|\iota_{2k+1}| = 2k + 1 < 2k + 2$). Moreover, every positive-degree Wu class of the stably framed manifold $M$ vanishes, killing the indeterminacy $f_x^* H^{4k+2+N}(\Sigma^N K(\mathbb{F}_2, 2k+1); \mathbb{F}_2)$. Hence the functional Steenrod square $q(x) = \langle \operatorname{Sq}^{2k+2}_{f_x}(\Sigma^N \iota_{2k+1}), [S^{4k+2+N}] \rangle \in \mathbb{F}_2$ defines a canonical **quadratic refinement** $q \colon V \to \mathbb{F}_2$ satisfying

$$
q(x + y) = q(x) + q(y) + \langle x, y \rangle \qquad \text{for all } x, y \in V.
$$

For any symplectic basis $e_1, f_1, \dots, e_g, f_g$ of $(V, \langle -, - \rangle)$, the **Kervaire–Arf invariant** of $(M, \varphi)$ is

$$
\Phi(M, \varphi) = \operatorname{Arf}(V, q) = \sum_{i=1}^{g} q(e_i)\, q(f_i) \in \mathbb{Z}/2.
$$

By Browder (1969, Sections 1–3), $\Phi(M, \varphi)$ is independent of the symplectic basis and of the framed cobordism class of $(M, \varphi)$, defining a homomorphism $\Phi \colon \Omega_{4k+2}^{\mathrm{fr}} \xrightarrow{\sim} \pi_{4k+2}^s \to \mathbb{Z}/2$.

## Expansion

Break the construction and well-definedness into: (1) definition of the functional Steenrod square $\operatorname{Sq}^{2k+2}_{f_x}(\Sigma^N \iota_{2k+1})$ for $f_x = (\Sigma^N h_x) \circ c$ and proof of vanishing indeterminacy via vanishing Wu classes; (2) verification of the quadratic identity $q(x + y) = q(x) + q(y) + \langle x, y \rangle$ from the Cartan formula; (3) basis independence of the Arf invariant on a finite-dimensional symplectic $\mathbb{F}_2$-space; and (4) framed cobordism invariance via relative Poincaré duality.

## Depends on

- [Framed bordism ring](../spectra-and-framed-bordism/framed-bordism-ring.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../orientation-duality/poincare-duality-theorem.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)
- [Alternating bilinear forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/bilinear-forms-are-determined-on-pairs-of-basis/alternating-bilinear-forms.md), for the condition $\langle x,x\rangle=0$ on the middle cohomology pairing.
- [Nondegenerate bilinear forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/bilinear-forms-are-determined-on-pairs-of-basis/nondegenerate-bilinear-forms.md), for separation in both arguments of the pairing.
- [The interaction term of an additive increment](../../../../LinearAlgebra/bilinear-and-quadratic-forms/polarization-by-finite-differences/the-interaction-term-of-an-additive-increment.md), for the polarization of $q$ in the quadratic refinement identity.
- [Is Symplectic Basis](../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-symplectic-basis.md), for the pairs $e_i,f_i$ in the Arf sum.

## Proof depends on

- [Framed bordism ring](../spectra-and-framed-bordism/framed-bordism-ring.md)
- [Pontryagin–Thom isomorphism for framed cobordism](../spectra-and-framed-bordism/pontryagin-thom-framed-bordism.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../orientation-duality/poincare-duality-theorem.md)
- [Mod-2 Steenrod squares](../steenrod-algebra-and-adams-spectral-sequence/steenrod-squares.md)
- [Linear Darboux theorem](../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md), for existence of a symplectic basis of the finite-dimensional $\mathbb F_2$-space with its nondegenerate alternating pairing.

## Sources

- M. A. Kervaire and J. W. Milnor, [“Groups of homotopy spheres: I”](https://doi.org/10.2307/1970128), *Annals of Mathematics* **77** (1963), 504–537, Section 8.
- W. Browder, [“The Kervaire invariant of framed manifolds and its generalization”](https://doi.org/10.2307/1970686), *Annals of Mathematics* **90** (1969), 157–186, Sections 1–3.
