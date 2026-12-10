# Twisted adjoint action of the Lipschitz group and hyperplane reflections

For a nondegenerate quadratic space over a field of characteristic not two, the twisted adjoint representation maps the Lipschitz group into the orthogonal group, with every anisotropic vector acting as the hyperplane reflection across its orthogonal complement.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a finite-dimensional nondegenerate quadratic space over $K$, and write $\mathrm{O}(V, Q) = \{\varphi \in \mathrm{GL}(V) : Q(\varphi(v)) = Q(v)\text{ for all }v \in V\}$ for its orthogonal group.

1. **Hyperplane reflection formula:** Every anisotropic vector $u \in V$ ($Q(u) \ne 0$) is invertible in $C\ell(V, Q)$ with $u^{-1} = Q(u)^{-1} u$, belongs to $\Gamma(V, Q)$, and acts via $\widetilde{\operatorname{Ad}}_u$ as the hyperplane reflection $\tau_u$ across $u^\perp$:

$$
\widetilde{\operatorname{Ad}}_u(v) = -u v u^{-1} = v - \frac{2 B_Q(u, v)}{Q(u)}\, u = \tau_u(v) \qquad (v \in V).
$$

(Here $\tau_u(u) = -u$ and $\tau_u(w) = w$ for $w \in u^\perp$.)

2. **Homogeneity and orthogonal image:** Every $x \in \Gamma(V, Q)$ is homogeneous of pure parity ($x \in C\ell^+(V, Q)$ or $x \in C\ell^-(V, Q)$), and $\widetilde{\operatorname{Ad}}_x$ preserves the quadratic form $Q$:

$$
Q\bigl(\widetilde{\operatorname{Ad}}_x(v)\bigr) = \bigl(\alpha(x) v x^{-1}\bigr)^2 = Q(v) \qquad (v \in V).
$$

Hence $\widetilde{\operatorname{Ad}}$ restricts to a group homomorphism $\widetilde{\operatorname{Ad}} : \Gamma(V, Q) \to \mathrm{O}(V, Q)$.

3. **Kernel:** The kernel of $\widetilde{\operatorname{Ad}} : \Gamma(V, Q) \to \mathrm{O}(V, Q)$ is precisely the scalar unit group $K^\times \cdot 1 \subset C\ell^+(V, Q)$.

## Depends on

- [Lipschitz group and twisted adjoint action](lipschitz-group-and-twisted-adjoint.md)
- [Reflection attached to a vector and a linear form](../../../linear-maps-and-duality/linear-reflections/reflections/reflection.md)

## Proof depends on

- [Lipschitz group and twisted adjoint action](lipschitz-group-and-twisted-adjoint.md)
- [Volume element and center of a nondegenerate Clifford algebra](clifford-volume-element-and-center.md)
- [Reflection attached to a vector and a linear form](../../../linear-maps-and-duality/linear-reflections/reflections/reflection.md)

## Sources

- T. Y. Lam, [*Introduction to Quadratic Forms over Fields*](https://doi.org/10.1090/gsm/067), Graduate Studies in Mathematics 67, AMS, 2005, Ch. 5 (Clifford algebras).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147).
