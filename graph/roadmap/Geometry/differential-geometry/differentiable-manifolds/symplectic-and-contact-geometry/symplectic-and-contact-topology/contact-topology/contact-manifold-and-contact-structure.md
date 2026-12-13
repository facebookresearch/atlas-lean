# Contact manifolds, contact structures, and contactomorphisms

A contact structure on a $(2n+1)$-dimensional manifold is a maximally non-integrable hyperplane distribution locally defined as the kernel of a contact one-form $\alpha$ satisfying $\alpha \wedge (d\alpha)^n \neq 0$.

Let $M$ be a Hausdorff, second-countable smooth manifold without boundary of odd dimension $2n + 1$ ($n \ge 1$).

1. A smooth $1$-form $\alpha \in \Omega^1(M)$ is a **contact form** if the top-degree $(2n+1)$-form $\alpha \wedge (d\alpha)^n$ is nowhere vanishing on $M$; equivalently, $\alpha_p \neq 0$ and $(d\alpha)_p|_{\ker \alpha_p}$ is a nondegenerate symplectic bilinear form on the $2n$-plane $\ker \alpha_p$ at every $p \in M$. (In dimension $3$, this recovers the contact condition $\alpha \wedge d\alpha \neq 0$.)

2. A **contact structure** on $M$ is a smooth hyperplane subbundle $\xi \subset TM$ that is locally given as $\xi = \ker \alpha$ for a contact $1$-form $\alpha$. It is **co-orientable** when $\xi = \ker \alpha$ for a globally defined contact form $\alpha$; such an $\alpha$ is unique up to multiplication by a smooth nowhere-vanishing function $f : M \to \mathbb R \setminus \{0\}$. Once a co-orientation of $\xi$ has been fixed, $\xi$ is **co-oriented** and $\alpha$ is determined by $\xi$ up to multiplication by a smooth positive function $f : M \to (0, \infty)$. The pair $(M, \xi)$ is a **contact manifold**.

3. On $\mathbb R^{2n+1}$ with coordinates $(z, x_1, \dots, x_n, y_1, \dots, y_n)$, the **standard contact form** is $\alpha_{\mathrm{std}} = dz - \sum_{i=1}^n y_i\,dx_i$ and $\xi_{\mathrm{std}} = \ker \alpha_{\mathrm{std}}$.

4. A diffeomorphism $\varphi : (M_1, \xi_1) \to (M_2, \xi_2)$ is a **contactomorphism** if $d\varphi(\xi_1) = \xi_2$; for co-oriented contact forms $\xi_j = \ker \alpha_j$, this holds iff $\varphi^*\alpha_2 = f \alpha_1$ for a smooth nowhere-vanishing function $f : M_1 \to \mathbb R \setminus \{0\}$ (and is co-orientation-preserving when $f > 0$).

## Depends on

- [Smooth one-forms](../../weinstein-conjecture/one-form.md)
- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)

## Proof depends on

- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Chapter 1, §1.1 (Contact structures, contact forms, and contactomorphisms).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Contact manifolds).
- H. Geiges, Contact manifold – definition, *Bulletin of the Manifold Atlas* (2013), §1 (Definition).
