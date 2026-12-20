# Gromov's non-squeezing theorem

For any $n \ge 1$ and $r > R > 0$, there is no symplectic embedding of the $2n$-ball $B^{2n}(r)$ into the symplectic cylinder $Z^{2n}(R) = B^2(R) \times \mathbb R^{2n-2}$, so the Gromov width of $Z^{2n}(R)$ equals $\pi R^2$.

Fix an integer $n \ge 1$ and positive reals $r, R > 0$. Equip $\mathbb R^{2n}$ with the standard symplectic form $\omega_0 = \sum_{j=1}^n dx_j \wedge dy_j$, let $B^{2n}(r) = \{z \in \mathbb R^{2n} : |z| < r\}$, and let

$$
Z^{2n}(R) = B^2(R) \times \mathbb R^{2n-2} = \bigl\{(x_1, y_1, \dots, x_n, y_n) \in \mathbb R^{2n} : x_1^2 + y_1^2 < R^2\bigr\}.
$$

Then a symplectic embedding $(B^{2n}(r), \omega_0) \hookrightarrow (Z^{2n}(R), \omega_0)$ exists if and only if $r \le R$. Equivalently,

$$
c_G(Z^{2n}(R), \omega_0) = \pi R^2,
$$

and $c_G$ is a normalized symplectic capacity.

In Gromov's proof, any symplectic embedding of a slightly smaller closed ball $\overline{B^{2n}(r')}$ ($r' < r$) into $Z^{2n}(R)$ embeds into $(S^2(a) \times T^{2n-2}, \omega_{S^2} \oplus \omega_T)$ with $\operatorname{Area}(S^2(a)) = \pi R^2 + \varepsilon$. Extending the pushforward of $J_0$ to a compatible almost complex structure $J$ on $S^2 \times T^{2n-2}$, a degree-$1$ $J$-holomorphic sphere through $\varphi(0)$ exists with symplectic area $\pi R^2 + \varepsilon$; pulling its intersection with $\varphi(B^{2n}(r'))$ back to $B^{2n}(r')$ and applying the flat monotonicity lemma gives $\pi (r')^2 \le \pi R^2 + \varepsilon$. Letting $r' \uparrow r$ and $\varepsilon \downarrow 0$ forces $r \le R$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Gromov width of a symplectic manifold](gromov-width.md)

## Proof depends on

- [Monotonicity lemma for $J$-holomorphic curves](../pseudoholomorphic-curves-and-gromov-witten-theory/monotonicity-lemma-for-j-holomorphic-curves.md)
- [Gromov compactness theorem](../pseudoholomorphic-curves-and-gromov-witten-theory/compactness-of-stable-holomorphic-maps.md)
- [Transversality and regular moduli spaces of simple $J$-holomorphic curves](../pseudoholomorphic-curves-and-gromov-witten-theory/transversality-and-regular-moduli-spaces-of-simple-j-holomorphic-curves.md)
- [Genus-zero Gromov–Witten invariants and quantum cohomology](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)

## Sources

- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §0.3.A (Non-squeezing theorem).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Gromov's non-squeezing theorem).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §9.3 (Proof of Gromov's non-squeezing theorem via $J$-holomorphic spheres).
