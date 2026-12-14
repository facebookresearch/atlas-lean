# Novikov rings and Novikov fields in symplectic topology

Novikov rings are downward-finite formal series completions indexed by real symplectic areas, providing the algebraic coefficient rings and fields needed to make infinite counts of pseudoholomorphic curves converge in Floer theory and Fukaya categories.

Let $\mathbb K$ be a field (typically $\mathbb Q$, $\mathbb C$, or $\mathbb F_2$).

1. The **universal Novikov field** over $\mathbb K$ is the set of formal series

    $$
    \Lambda = \left\{\sum_{i=0}^\infty a_i T^{\lambda_i} : a_i \in \mathbb K,\; \lambda_i \in \mathbb R,\; \lim_{i\to\infty} \lambda_i = +\infty\right\}
    $$

    (equivalently, functions $\mathbb R \to \mathbb K$ whose support intersects $(-\infty, C]$ in a finite set for every $C \in \mathbb R$). Equipped with Cauchy convolution multiplication and the valuation

    $$
    \operatorname{val}\!\left(\sum_{i=0}^\infty a_i T^{\lambda_i}\right) = \min\{\lambda_i : a_i \neq 0\}
    $$

    (with $\operatorname{val}(0) = +\infty$), $\Lambda$ is a non-Archimedean valued field, and $\Lambda_0 = \{x \in \Lambda : \operatorname{val}(x) \ge 0\}$ is its valuation subring (the **universal Novikov ring**).

2. Given a closed symplectic manifold $(M, \omega)$ with spherical period homomorphism $\omega : \pi_2(M) \to \mathbb R$ and Chern class $c_1 : \pi_2(M) \to \mathbb Z$, the **spherical Novikov ring** $\Lambda_\omega$ is the completion of the group ring $\mathbb K[\Gamma]$ (where $\Gamma = \pi_2(M) / (\ker\omega \cap \ker c_1)$) consisting of formal sums $\sum_{A \in \Gamma} a_A e^A$ such that $\{A \in \Gamma : a_A \neq 0,\; \omega(A) \le C\}$ is finite for every $C \in \mathbb R$; it is graded by $\deg(e^A) = -2 c_1(A)$ and acts on capped loops by $e^A \cdot [x, \bar x] = [x, \bar x \# (-A)]$ (raising symplectic action by $+\omega(A)$).

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Global tame and compatible almost complex structures on symplectic manifolds](../pseudoholomorphic-curves-and-gromov-witten-theory/tame-and-compatible-almost-complex-structures-on-manifolds.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)

## Sources

- H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer Memorial Volume*, Progr. Math. 133, Birkhäuser, 1995, 483–524, §4, [doi:10.1007/978-3-0348-9217-9_20](https://doi.org/10.1007/978-3-0348-9217-9_20).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §11.1 (Novikov rings in quantum cohomology and Floer theory).
- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, *Lagrangian Intersection Floer Theory: Anomaly and Obstruction*, AMS/IP Studies in Advanced Mathematics 46, American Mathematical Society, 2009, [doi:10.1090/amsip/046.1](https://doi.org/10.1090/amsip/046.1), §1.1 and §2.1 (Universal Novikov ring and field).
