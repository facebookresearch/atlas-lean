# Complex spinor bundle and chiral half-spinor splitting

Associated with a spin structure on an oriented Riemannian manifold is the complex Hermitian spinor bundle $\Sigma M$, carrying a fiberwise skew-adjoint Clifford action and, in even dimensions, an orthogonal chirality splitting $\Sigma M = \Sigma^+ M \oplus \Sigma^- M$.

Let $(M, g)$ be a smooth oriented $n$-dimensional Riemannian manifold ($n \ge 1$) equipped with a spin structure $(P_{\mathrm{Spin}(n)}(M), \Lambda)$, and let $\Delta_n$ be the complex spinor representation of $\mathrm{Spin}(n)$ of complex dimension $2^{\lfloor n/2 \rfloor}$, endowed with a $\mathrm{Spin}(n)$-invariant Hermitian inner product $\langle \cdot, \cdot \rangle$ for which unit vectors in $\mathbb{R}^n$ act skew-adjointly (under $v \cdot w + w \cdot v = -2 g(v, w)$).

1. **Complex spinor bundle:** The **complex spinor bundle** is the associated Hermitian vector bundle

$$
\Sigma M = P_{\mathrm{Spin}(n)}(M) \times_{\mathrm{Spin}(n)} \Delta_n \longrightarrow M,
$$

of complex rank $2^{\lfloor n/2 \rfloor}$, carrying a canonical smooth fiberwise Clifford multiplication $c : C\ell(TM, g) \otimes_{\mathbb{R}} \Sigma M \to \Sigma M$ induced by the $\mathrm{Spin}(n)$-equivariant Clifford action of $C\ell(0, n)$ on $\Delta_n$.

2. **Chiral splitting in even dimensions:** When $n = 2m$ is even, the global section $\omega_{\mathbb{C}} = i^m e_1 \cdots e_{2m}$ of $\mathbb{C}\ell(TM)$ (independent of the choice of positively oriented local orthonormal frame $\{e_1, \dots, e_{2m}\}$) satisfies $\omega_{\mathbb{C}}^2 = 1$ and $\omega_{\mathbb{C}}^* = \omega_{\mathbb{C}}$, splitting $\Sigma M$ orthogonally into its $\pm 1$ eigenbundles:

$$
\Sigma M = \Sigma^+ M \oplus \Sigma^- M, \qquad \Sigma^\pm M = P_{\mathrm{Spin}(2m)}(M) \times_{\mathrm{Spin}(2m)} \Delta_{2m}^\pm,
$$

each of complex rank $2^{m-1}$, with Clifford multiplication by every tangent vector mapping $\Sigma^\pm M$ into $\Sigma^\mp M$.

## Depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Spin structure on an oriented Riemannian manifold](spin-structure-on-oriented-riemannian-manifold.md)
- [Complex spinor representations and Weyl chirality decomposition](../pin-spin-and-spin-c-groups/complex-spinor-representation-and-chirality.md)

## Proof depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Spin structure on an oriented Riemannian manifold](spin-structure-on-oriented-riemannian-manifold.md)
- [Complex spinor representations and Weyl chirality decomposition](../pin-spin-and-spin-c-groups/complex-spinor-representation-and-chirality.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
