# Ringström's Bianchi IX Mixmaster attractor theorem

Generic Bianchi IX cosmologies, in vacuum or with an orthogonal perfect fluid softer than stiff matter, converge toward the initial singularity to the Mixmaster attractor formed by the Kasner circle and the vacuum Bianchi II orbits joining its points.

Setting: units $c = 8\pi G = 1$. A Bianchi class A spacetime with orthonormal frame $\{n, e_1, e_2, e_3\}$, $n$ normal to the homogeneous slices, commutators $[e_2,e_3] = n_1 e_1$ and cyclic permutations, and diagonal shear; Bianchi IX means $n_1, n_2, n_3 > 0$. Matter is either absent or an orthogonal perfect fluid with $p = (\gamma - 1)\rho$ and $2/3 < \gamma < 2$. Near the singularity the Hubble scalar $H = \theta/3$ is positive and the Wainwright–Hsu variables $\Sigma_\pm = \sigma_\pm/H$, $N_i = n_i/H$, $\Omega = \rho/(3H^2)$, with time $\tau$ given by $dt/d\tau = 1/H$, satisfy the constraint

$$
\Omega + \Sigma_+^2 + \Sigma_-^2 + \tfrac34\big(N_1^2 + N_2^2 + N_3^2 - 2N_1N_2 - 2N_2N_3 - 2N_3N_1\big) = 1.
$$

The singularity corresponds to $\tau \to -\infty$. Solutions of Taub type are those in the invariant sets where two of the $N_i$ coincide and the shear is correspondingly axisymmetric (for example $N_2 = N_3$ and $\Sigma_- = 0$).

**Theorem (Ringström 2001).** For every Bianchi IX solution that is not of Taub type, in vacuum or with an orthogonal perfect fluid with $2/3 < \gamma < 2$,

$$
\lim_{\tau \to -\infty}\big(\Omega + N_1N_2 + N_2N_3 + N_3N_1\big) = 0.
$$

Equivalently, the solution converges toward the singularity to the attractor $\mathcal{A} = \{\Omega = 0,\ N_iN_j = 0 \text{ for } i \ne j\}$ within the constraint surface, the closure of the set of vacuum Bianchi II states (the Kasner circle together with the Bianchi II vacuum orbits).

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Ricci curvature](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Derive the orthonormal-frame Einstein equations for Bianchi class A with orthogonal perfect fluid and the Wainwright–Hsu system, with $q = 2(\Sigma_+^2 + \Sigma_-^2) + \tfrac12(3\gamma - 2)\Omega$ and

    $$
    N_1' = (q - 4\Sigma_+)N_1, \qquad N_{2,3}' = \big(q + 2\Sigma_+ \pm 2\sqrt3\,\Sigma_-\big)N_{2,3}, \qquad \Omega' = \big(2q - (3\gamma - 2)\big)\Omega.
    $$

2. Identify the Kasner circle of fixed points, the Bianchi II vacuum heteroclinic orbits and the induced Kasner map.
3. Use monotone functions to show $\Omega \to 0$ and that the product $N_1N_2N_3$ tends to zero toward the singularity.
4. Analyse solutions near the Kasner circle and near the Taub points, showing that generic solutions cannot converge to a Taub point and that at most one $N_i$ can be non-negligible at a time.
5. Combine the local analyses into the global statement that $N_iN_j \to 0$ for $i \ne j$.

## Sources

- H. Ringström, "The Bianchi IX attractor", Annales Henri Poincaré 2 (2001), no. 3, 405–500. arXiv: gr-qc/0006035. Main theorem.
- J. Wainwright and G. F. R. Ellis (eds.), Dynamical Systems in Cosmology, Cambridge University Press, 1997. ISBN 978-0-521-55457-2. Expansion-normalized variables for Bianchi class A.
