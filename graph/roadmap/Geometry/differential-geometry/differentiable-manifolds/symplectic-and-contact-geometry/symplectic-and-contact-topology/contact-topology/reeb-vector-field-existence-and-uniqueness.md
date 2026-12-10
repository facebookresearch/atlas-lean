# Existence, uniqueness, and invariance of the Reeb vector field

Every contact form on a $(2n+1)$-dimensional manifold determines a unique smooth Reeb vector field transverse to the contact distribution, and its flow preserves the contact form and contact volume.

Let $(M, \alpha)$ be a smooth $(2n+1)$-dimensional manifold ($n \ge 1$) equipped with a contact $1$-form $\alpha$ (so $\alpha \wedge (d\alpha)^n$ vanishes nowhere).

1. **Existence and uniqueness:** There exists a unique smooth vector field $R_\alpha$ on $M$, the **Reeb vector field** of $\alpha$, satisfying at every $p \in M$

    $$
    \iota_{R_\alpha} d\alpha = 0 \qquad \text{and} \qquad \alpha(R_\alpha) = 1.
    $$

    At each point $p \in M$, the tangent space splits as $T_p M = \mathbb R R_\alpha(p) \oplus \ker \alpha_p$, where $\mathbb R R_\alpha(p) = \ker(d\alpha_p)$ is $1$-dimensional because $d\alpha_p$ is alternating of maximal rank $2n$ on the $(2n+1)$-dimensional space $T_p M$.

2. **Invariance under the Reeb flow:** By Cartan's magic formula,

    $$
    \mathcal L_{R_\alpha} \alpha = d(\iota_{R_\alpha}\alpha) + \iota_{R_\alpha} d\alpha = d(1) + 0 = 0,
    $$

    so $\mathcal L_{R_\alpha} d\alpha = 0$ and the local flow of $R_\alpha$ consists of strict contactomorphisms preserving $\alpha$, $d\alpha$, and the contact volume form $\alpha \wedge (d\alpha)^n$.

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Reeb vector fields](../../weinstein-conjecture/is-reeb-vector-field.md)
- [Smooth vector fields](../../weinstein-conjecture/smooth-vector-field.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)

## Proof depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Reeb vector fields](../../weinstein-conjecture/is-reeb-vector-field.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), §1.5 (Lemma 1.5.1, Existence and uniqueness of the Reeb vector field).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Reeb vector fields on contact manifolds).
