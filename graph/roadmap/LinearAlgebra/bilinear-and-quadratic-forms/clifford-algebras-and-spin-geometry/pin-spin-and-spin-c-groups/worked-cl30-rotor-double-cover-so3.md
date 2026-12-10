# Worked Cl(3, 0) capstone: unit rotor action and explicit 2-to-1 double cover Spin(3) -> SO(3)

In $C\ell(3, 0)$, the unit rotor $R = \cos(\theta/2) - e_{12}\sin(\theta/2) \in \mathrm{Spin}(3)$ satisfies $R\tilde{R} = 1$, rotates $e_1$ to $\cos(\theta)e_1 + \sin(\theta)e_2$ via the sandwich product $R e_1 \tilde{R}$, and exhibits the $2$-to-$1$ double cover $\mathrm{Spin}(3) \to \mathrm{SO}(3)$ because $+R$ and $-R$ induce the identical rotation.

Work in $C\ell(3, 0)$ ($e_i^2 = 1$, $e_r e_s = -e_s e_r$ for $r \ne s$). For any real angle $\theta \in \mathbb{R}$, define the even multivector (unit rotor in the $(e_1, e_2)$-plane)

$$
R(\theta) = \cos\!\left(\frac{\theta}{2}\right) - e_{12} \sin\!\left(\frac{\theta}{2}\right) = \exp\!\left(-\frac{\theta}{2}\, e_{12}\right) \in C\ell^+(3, 0).
$$

1. **Unit norm and membership in $\mathrm{Spin}(3)$:** Reversion sends $\widetilde{e_{12}} = e_2 e_1 = -e_{12}$, so $\widetilde{R(\theta)} = \cos(\theta/2) + e_{12}\sin(\theta/2)$ and

$$
R(\theta)\,\widetilde{R(\theta)} = \cos^2\!\left(\frac{\theta}{2}\right) - e_{12}^2 \sin^2\!\left(\frac{\theta}{2}\right) = \cos^2\!\left(\frac{\theta}{2}\right) + \sin^2\!\left(\frac{\theta}{2}\right) = 1.
$$

Factoring $R(\theta) = e_1 \bigl(\cos(\theta/2) e_1 - \sin(\theta/2) e_2\bigr)$ expresses $R(\theta)$ as a product of two unit vectors in $\mathbb{R}^3$, so $R(\theta) \in \mathrm{Spin}(3)$.

2. **Exact sandwich rotation formula:** Since $e_{12} e_1 = -e_2 = -e_1 e_{12}$ and $e_{12} e_2 = e_1 = -e_2 e_{12}$ while $e_{12} e_3 = e_3 e_{12}$, direct expansion gives

$$
R(\theta)\, e_1\, \widetilde{R(\theta)} = \bigl(\cos(\theta/2) - e_{12}\sin(\theta/2)\bigr)^2 e_1 = \bigl(\cos\theta - e_{12}\sin\theta\bigr) e_1 = \cos(\theta)\, e_1 + \sin(\theta)\, e_2,
$$

and similarly $R(\theta)\, e_2\, \widetilde{R(\theta)} = -\sin(\theta)\, e_1 + \cos(\theta)\, e_2$ and $R(\theta)\, e_3\, \widetilde{R(\theta)} = e_3$. Thus $v \mapsto R(\theta) v \widetilde{R(\theta)}$ is exact counterclockwise rotation by angle $\theta$ in the $(e_1, e_2)$-plane about $e_3$.

3. **Explicit $2$-to-$1$ double cover:** For every $x \in \mathrm{Spin}(3)$ and every $v \in \mathbb{R}^3$, $(-x) v \widetilde{(-x)} = x v \tilde{x}$. In particular, $+R(\theta)$ and $-R(\theta) = R(\theta + 2\pi)$ are distinct elements of $\mathrm{Spin}(3)$ inducing the identical rotation in $\mathrm{SO}(3)$, and $\widetilde{\operatorname{Ad}} : \mathrm{Spin}(3) \to \mathrm{SO}(3)$ has exact fiber $\{\pm R\}$ over every rotation.

## Depends on

- [Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions](worked-cl30-even-subalgebra-quaternion-isomorphism.md)
- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)

## Proof depends on

- [Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions](worked-cl30-even-subalgebra-quaternion-isomorphism.md)
- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 2, §2.7 (p. 43).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 5 (pp. 67–79) and Ch. 17 (pp. 219–230).
