# Floer data on a wrapped disk

**Definition (Abouzaid, Definition 4.1, p. 205).** Let $(M,\lambda)$ be a Liouville manifold with symplectic form $d\lambda$ and radial coordinate $r$ on its cylindrical end. Write $\psi^a$ for Liouville flow at time $\log a$, for $a>0$. Fix a Hamiltonian $H$ equal to $r^2$ outside a compact set and a family $I_t$, $0\le t\le 1$, of compatible almost complex structures of contact type, meaning $\lambda\circ I_t=dr$ on the end. On a smooth disk $S$ with one boundary output and $d\ge 2$ boundary inputs removed, a Floer datum in the quadratic model consists of:

- A negative strip-like end at the output and positive strip-like ends at the inputs, each with coordinates $(s,t)$ and $t\in[0,1]$.
- A function $\rho_S$ on the boundary with values in $[1,\infty)$, constant near each puncture. Denote its values there by $w_0$ at the output and $w_1,\ldots,w_d$ at the inputs.
- A closed one-form $\alpha_S$ on $S$ that pulls back to zero on its boundary arcs. In the strip coordinates at end $k$ it is $w_k\,dt$.
- A family $H_S$ of Hamiltonians on $M$, parametrized by $S$, each equal to $r^2$ outside a compact set, and a family $I_S$ of compatible contact-type almost complex structures. At end $k$ these families are $w_k^{-2}(H\circ\psi^{w_k})$ and $(\psi^{w_k})^*I_t$, respectively.

Stokes' theorem on the disk with its ends truncated gives $w_0=\sum_{k=1}^d w_k$: the boundary arcs contribute zero, and the output cross-section has the opposite orientation from the input cross-sections. The end Hamiltonians retain the quadratic growth because $\psi^a$ sends $r$ to $ar$ on the cylindrical end (equation (3.5) and Lemma 3.1, p. 200).

## Depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Moduli of boundary-marked disks and consistent strip-like ends](moduli-of-boundary-marked-disks-and-strip-like-ends.md)
- [Admissible wrapping Hamiltonians, Reeb chords, and the exact action functional](quadratic-hamiltonians-and-reeb-chord-action-filtration.md)

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §2 (pp. 195, 197, equations (2.6) and (2.8)), §3.2 (p. 200, equation (3.5) and Lemma 3.1), and §4.1 (p. 205, Definition 4.1), [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
