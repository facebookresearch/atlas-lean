# Spinor norm homomorphism on the Lipschitz and orthogonal groups

The Clifford norm $N(x) = x \bar{x}$ takes nonzero scalar values on the Lipschitz group and descends to the spinor norm homomorphism from the orthogonal group into the square-class group $K^\times / (K^\times)^2$.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a finite-dimensional nondegenerate quadratic space over $K$ with orthogonal group $\mathrm{O}(V, Q) = \{\varphi \in \mathrm{GL}(V) : Q(\varphi(v)) = Q(v)\}$ and special orthogonal group $\mathrm{SO}(V, Q) = \{\varphi \in \mathrm{O}(V, Q) : \det(\varphi) = 1\}$, and denote by $\bar{x} = \alpha(\tilde{x})$ Clifford conjugation and by $\tilde{x}$ reversion on $C\ell(V, Q)$.

1. **Norm homomorphism on $\Gamma(V, Q)$:** Define $N(x) = x \bar{x}$ and $N_{\mathrm{rev}}(x) = x \tilde{x}$. For every $x = \lambda u_1 \cdots u_k \in \Gamma(V, Q)$ with $\lambda \in K^\times$ and anisotropic $u_i \in V$, both values lie in $K^\times$:

$$
N(x) = (-1)^k \lambda^2 \prod_{i=1}^k Q(u_i) \in K^\times, \qquad N_{\mathrm{rev}}(x) = \lambda^2 \prod_{i=1}^k Q(u_i) \in K^\times.
$$

Both $N, N_{\mathrm{rev}} : \Gamma(V, Q) \to K^\times$ are group homomorphisms that coincide on $\Gamma^+(V, Q)$ and satisfy $N(\lambda) = N_{\mathrm{rev}}(\lambda) = \lambda^2$ for $\lambda \in K^\times$.

2. **Spinor norm on $\mathrm{O}(V, Q)$:** Because $N_{\mathrm{rev}}(K^\times) = (K^\times)^2$, $N_{\mathrm{rev}}$ descends through $\widetilde{\operatorname{Ad}} : \Gamma(V, Q) \twoheadrightarrow \mathrm{O}(V, Q)$ to a well-defined group homomorphism (the **spinor norm**)

$$
\theta : \mathrm{O}(V, Q) \longrightarrow K^\times / (K^\times)^2, \qquad \theta(\tau_{u_1} \cdots \tau_{u_k}) = \prod_{i=1}^k Q(u_i) \bmod (K^\times)^2,
$$

which is independent of the chosen reflection factorization of an orthogonal map. (Using $N$ instead of $N_{\mathrm{rev}}$ multiplies $\theta(\varphi)$ by the class of $\det(\varphi) \in \{\pm 1\}$ in $K^\times / (K^\times)^2$, and the two agree identically on $\mathrm{SO}(V, Q)$.)

3. **Real indefinite interpretation:** For $(V, Q) = \mathbb{R}^{p, q}$, $K^\times / (K^\times)^2 \cong \{\pm 1\}$, and $\ker(\theta|_{\mathrm{SO}(p, q)}) = \mathrm{SO}^+(p, q)$ is the identity component of $\mathrm{SO}(p, q)$ (the proper orthochronous group when $p = 1$ or $q = 1$).

## Depends on

- [Lipschitz group and twisted adjoint action](lipschitz-group-and-twisted-adjoint.md)

## Proof depends on

- [Vector-product characterization and exact sequence of the Lipschitz group](lipschitz-group-vector-generation-and-exact-sequence.md)

## Sources

- T. Y. Lam, [*Introduction to Quadratic Forms over Fields*](https://doi.org/10.1090/gsm/067), Graduate Studies in Mathematics 67, AMS, 2005, Ch. 5 (Clifford algebras).
- W. Scharlau, [*Quadratic and Hermitian Forms*](https://doi.org/10.1007/978-3-642-69971-9), Springer, 1985, Ch. 9.
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147).
