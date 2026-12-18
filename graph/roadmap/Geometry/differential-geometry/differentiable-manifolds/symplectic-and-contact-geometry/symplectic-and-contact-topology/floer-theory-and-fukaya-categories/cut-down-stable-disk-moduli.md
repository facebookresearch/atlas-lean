# Stable disk moduli with boundary incidence constraints

Let $L$ be a compact Lagrangian submanifold without boundary in a closed symplectic manifold $(M,\omega)$, and let $J$ be an almost complex structure for which $\omega(\cdot,J\cdot)$ is a Riemannian metric. Fix an integer $k\ge 0$ and a relative disk class $\beta$, meaning a homotopy class of maps $(D^2,\partial D^2)\to(M,L)$ through maps of pairs, without fixing a boundary basepoint.

Write $\mathcal M_{k+1}(\beta;L)$ for the space of stable $J$-holomorphic maps in class $\beta$ from marked nodal disks. The domains consist of disks joined at boundary nodes, with possible sphere components attached at interior nodes, such that smoothing all nodes gives a single disk. The distinct marks $z_0,\ldots,z_k$ lie on the boundary away from nodes and occur in that cyclic order on the oriented boundary of the smoothing. The map $u$ sends the disk boundaries into $L$ and satisfies $du\circ j=J\circ du$ on each component with complex structure $j$. Its relative class is computed by precomposing with the collapse from the smoothed disk, which pinches the core arcs at boundary nodes and the core circles at interior nodes. Two maps are identified by a biholomorphism of domains preserving the marks and intertwining the maps. Stability means that the group of such automorphisms of a marked map is finite. Put $\operatorname{ev}_i([u,z_0,\ldots,z_k])=u(z_i)$ for $0\le i\le k$.

For each $1\le i\le k$, choose a smooth singular simplex $P_i:\Delta^{r_i}\to L$ with $r_i\ge 0$, where $\Delta^{r_i}$ is the standard simplex of dimension $r_i$. The cut-down moduli space is the fiber product

$$
F=\left\{(x,t_1,\ldots,t_k)\in\mathcal M_{k+1}(\beta;L)\times\prod_{i=1}^k\Delta^{r_i}:\ \operatorname{ev}_i(x)=P_i(t_i)\text{ for }1\le i\le k\right\}.
$$

Its output evaluation sends $(x,t_1,\ldots,t_k)$ to $\operatorname{ev}_0(x)$. For $k=0$ there are no incidence conditions, so $F=\mathcal M_1(\beta;L)$. Writing $n=\dim L$ and $\mu(\beta)$ for the Maslov index of the boundary tangent planes in a symplectic trivialization over a disk representative, the expected real dimension of $F$ is

$$
n+\mu(\beta)+k-2+\sum_{i=1}^k(r_i-n).
$$

This is a virtual dimension, not a claim that the fiber product is transverse or a manifold.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)

## Proof depends on

None.

## Sources

- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, “Lagrangian Floer Theory on Compact Toric Manifolds I,” Duke Mathematical Journal 151 (2010), arXiv:0802.1703v3, §3, the fiber product and expected-degree formula preceding equation (3.3) (arXiv p. 18); §11, the stable-map and cyclic-order conventions preceding Theorem 11.1 (arXiv p. 75).
