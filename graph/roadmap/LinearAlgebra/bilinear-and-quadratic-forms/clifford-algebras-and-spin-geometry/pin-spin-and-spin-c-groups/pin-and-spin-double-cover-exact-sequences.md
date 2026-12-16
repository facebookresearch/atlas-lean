# Exact double-cover sequences for Pin, Spin, and reduced Spin groups

Restricting the twisted adjoint representation to $\mathrm{Pin}(p, q)$, $\mathrm{Spin}(p, q)$, and $\mathrm{Spin}^+(p, q)$ produces short exact $2$-to-$1$ covering sequences over $\mathrm{O}(p, q)$, $\mathrm{SO}(p, q)$, and $\mathrm{SO}^+(p, q)$ with kernel $\{\pm 1\}$.

Let $p, q \ge 0$ with $n = p + q \ge 1$, let $\mathrm{O}(p, q) = \{\varphi \in \mathrm{GL}(\mathbb{R}^{p,q}) : Q_{p,q}(\varphi(v)) = Q_{p,q}(v)\}$, $\mathrm{SO}(p, q) = \{\varphi \in \mathrm{O}(p, q) : \det(\varphi) = 1\}$, and let $\mathrm{SO}^+(p, q) = \ker(\theta|_{\mathrm{SO}(p,q)})$ be the identity component of $\mathrm{SO}(p, q)$.

**Theorem (Double-cover exact sequences).** Restricting $\widetilde{\operatorname{Ad}}$ gives three short exact sequences of Lie groups with central kernel $\{\pm 1\}$:

$$
1 \longrightarrow \{\pm 1\} \longrightarrow \mathrm{Pin}(p, q) \xrightarrow{\;\widetilde{\operatorname{Ad}}\;} \mathrm{O}(p, q) \longrightarrow 1,
$$

$$
1 \longrightarrow \{\pm 1\} \longrightarrow \mathrm{Spin}(p, q) \xrightarrow{\;\widetilde{\operatorname{Ad}}\;} \mathrm{SO}(p, q) \longrightarrow 1,
$$

$$
1 \longrightarrow \{\pm 1\} \longrightarrow \mathrm{Spin}^+(p, q) \xrightarrow{\;\widetilde{\operatorname{Ad}}\;} \mathrm{SO}^+(p, q) \longrightarrow 1.
$$

Moreover:

1. **Signature invariance of $\mathrm{Spin}$ vs signature sensitivity of $\mathrm{Pin}$:** Since $C\ell^+(p, q) \cong C\ell^+(q, p)$, $\mathrm{Spin}(p, q) \cong \mathrm{Spin}(q, p)$ and $\mathrm{Spin}^+(p, q) \cong \mathrm{Spin}^+(q, p)$. By contrast, $\mathrm{Pin}(p, q)$ and $\mathrm{Pin}(q, p)$ are generally non-isomorphic (e.g. $\mathrm{Pin}(1, 0) \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ whereas $\mathrm{Pin}(0, 1) \cong \mathbb{Z}/4\mathbb{Z}$).
2. **Index:** For $p, q \ge 1$, $\mathrm{Spin}^+(p, q)$ has index $2$ in $\mathrm{Spin}(p, q)$ and is connected except when $(p, q) = (1, 1)$ (where $\mathrm{Spin}^+(1, 1) \cong \mathbb{R}^\times$ has two connected components).

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)

## Proof depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)
- [Vector-product characterization and exact sequence of the Lipschitz group](../clifford-structure-and-classification/lipschitz-group-vector-generation-and-exact-sequence.md)
- [Spinor norm homomorphism on the Lipschitz and orthogonal groups](../clifford-structure-and-classification/spinor-norm-homomorphism.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230).
