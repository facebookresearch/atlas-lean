# Wrapped Floer algebra of a cotangent fiber in $T^*S^1$

On the exact cylinder $T^*S^1 \cong \mathbb R \times (\mathbb R/\mathbb Z)$ with quadratic wrapping Hamiltonian, a cotangent fiber has one degree-$0$ time-$1$ chord for each integer winding number, vanishing differential, and unique holomorphic triangles yielding $CW^*(L, L) \cong \mathbb K[t, t^{-1}]$.

Let $M = T^*S^1 = \mathbb R_r \times (\mathbb R/\mathbb Z)_\theta$ carry the canonical Liouville $1$-form $\lambda = r\,d\theta$, symplectic form $\omega = dr \wedge d\theta$, standard complex structure $J(\partial_r) = \partial_\theta$, and quadratic wrapping Hamiltonian $H(r, \theta) = \frac{1}{2} r^2$. Under the convention $\iota_{X_H}\omega = -dH$, the Hamiltonian vector field is $X_H = r\,\partial_\theta$ with time-$1$ flow $\phi_H^1(r, \theta) = (r, \theta + r)$.

Let $L = T^*_0 S^1 = \{\theta = 0\}$ be the cotangent fiber at $0 \in S^1$, equipped with its constant grading and trivial Spin structure.

1. **Generators and vanishing differential:** The time-$1$ chords $x : [0, 1] \to T^*S^1$ of $X_H$ from $L$ to $L$ are the constant-radius winding paths $x_k(t) = (k, kt \bmod 1)$ indexed by $k \in \mathbb Z$. Every chord $x_k$ is nondegenerate and has Maslov degree $\deg(x_k) = 0$. Since $CW^*(L, L)$ is concentrated in degree $0$, the Floer differential vanishes identically ($\mu^1 = 0$) and all higher products vanish ($\mu^d = 0$ for $d \ge 3$ by degree reasons).

2. **Product structure:** Under the Liouville-rescaled triangle equation for $\mu^2 : CW^0(L, L) \otimes CW^0(L, L) \to CW^0(L, L)$, for every pair $(j, k) \in \mathbb Z^2$ there is a unique rigid perturbed holomorphic triangle connecting inputs $x_j$ and $x_k$ to output $x_{j+k}$ (corresponding to concatenation of loops of winding numbers $j$ and $k$), contributing $+1$ with coherent Spin signs:

$$
\mu^2(x_k, x_j) = x_{j+k}, \qquad \text{giving an } A_\infty\text{-isomorphism } CW^*(L, L) \cong \mathbb K[t, t^{-1}] \text{ via } x_k \mapsto t^k.
$$

3. **Mirror algebra identification:** On the mirror algebraic torus $\mathbb G_m = \operatorname{Spec} \mathbb K[t, t^{-1}]$, the structure sheaf $\mathcal O_{\mathbb G_m}$ has endomorphism algebra $\operatorname{End}_{\operatorname{Coh}(\mathbb G_m)}(\mathcal O_{\mathbb G_m}) \cong \mathbb K[t, t^{-1}]$, matching $CW^*(L, L)$ directly as an $A_\infty$-algebra.

## Depends on

- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](wrapped-fukaya-category-of-a-liouville-manifold.md)

## Proof depends on

- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](wrapped-fukaya-category-of-a-liouville-manifold.md)

## Sources

- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §4.3 and §4.5 (Wrapped Floer cohomology of $T^*S^1$ and mirror symmetry for $\mathbb C^*$), [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
- M. Abouzaid, *On the wrapped Fukaya category and based loops*, J. Symplectic Geom. 10 (2012), 27–79, §1, [doi:10.4310/jsg.2012.v10.n1.a3](https://doi.org/10.4310/jsg.2012.v10.n1.a3).
