# Dirichlet–Neumann energy gap on a Voronoi cell

The Stokes energies of a rigid particle on its Voronoi cell with Dirichlet and with Neumann conditions on the cell boundary differ by an amount controlled by the particle's distance to its neighbours, decaying like the inverse $d$-th power of that distance.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$, $I = \bigcup_n I_n$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions and its notation $\mathbb M_0^{\mathrm{sym}}$, $|E|$ and $D(\psi)$.

*Voronoi cells and interparticle distances.* For each $n$ let

$$
V_n = \big\{x \in \mathbb R^d : \operatorname{dist}(x, I_n) < \operatorname{dist}(x, I_m) \text{ for all } m \ne n\big\}
$$

be the Voronoi cell of $I_n$, and let $\rho_n = \tfrac12\min_{m \ne n}\operatorname{dist}(I_n, I_m)$ be half the distance from $I_n$ to the other particles.

*Cell energies.* For $E \in \mathbb M_0^{\mathrm{sym}}$ let

$$
\mathcal E_{n,D}(E) = \inf\Big\{\int_{V_n}|D(\psi)|^2 \;:\; \psi \in H^1_0(V_n)^d,\ \operatorname{div}\psi = 0,\ (D(\psi) + E)|_{I_n} = 0\Big\},
$$

$$
\mathcal E_{n,N}(E) = \inf\Big\{\int_{V_n}|D(\psi)|^2 \;:\; \psi \in H^1(V_n)^d,\ \operatorname{div}\psi = 0,\ (D(\psi) + E)|_{I_n} = 0\Big\},
$$

with values in $[0, \infty]$, where $H^1_0(V_n) = W^{1,2}_0(V_n)$ is the space of [zero-boundary Sobolev functions](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md) on $V_n$. The first problem keeps the velocity correction zero on the cell boundary, the second leaves it free there.

*Weight.* For $t > 0$ let $\mu(t) = t^{-(5-d)/2}$ if $d < 5$, $\mu(t) = \log(2 + 1/t)$ if $d = 5$, and $\mu(t) = 1$ if $d > 5$.

**Statement.** There is a constant $C$ depending only on $d$ and $\rho$ such that, for every $n$ and every $E \in \mathbb M_0^{\mathrm{sym}}$, almost surely on the event $\rho_n > 0$,

$$
0 \le \mathcal E_{n,D}(E) - \mathcal E_{n,N}(E) \le C\,|E|^2\Big(\mu(\rho_n)\,\mathbf 1_{\rho_n < 1} + \rho_n^{-d}\,\mathbf 1_{\rho_n \ge 1}\Big).
$$

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)
- [Zero-boundary Sobolev spaces](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Proof depends on

None.

## Expansion

This node is to be broken down along the source's proof in Section 2.5. First, an admissible test field for the Dirichlet problem, constructed in an earlier work of the authors (cited there as their reference [13], Section 4.1), bounds $\mathcal E_{n,D}$ by a constant times $\mu(\rho_n)$. For $\rho_n \ge 1$ the source then shows three estimates: the gap equals the energy of the difference of the Dirichlet and Neumann minimizers on the cell (Eq. (2.34)); through the Stokes equations satisfied by the two minimizers, their energy identities and the boundary trace estimate of Lemma 2.5 (ii), the gap is bounded by the square root of the energy of that difference near the particle (Eq. (2.35)); and a mean-value estimate with a rigid inclusion bounds that local energy by $\rho_n^{-d}$ times the energy on the whole cell (Eq. (2.38)), proved by comparing the difference with the solution of an auxiliary Dirichlet Stokes problem on the cell and using the mean-value property of Lemma 2.6.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 2.1, Eqs. (2.1) and (2.2), pp. 21–22; Section 2.2, the Voronoi tessellation and Eqs. (2.9)–(2.10), pp. 24–25, and Lemma 2.4, Eq. (2.14), p. 26; proof in Section 2.5, pp. 38–41, with Lemmas 2.5 and 2.6 of Section 2.3, pp. 30–32.
