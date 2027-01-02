# Energy and Euler equations for a relativistic perfect fluid

Let $T$ be the [perfect-fluid tensor](perfect-fluid-stress-energy.md) for smooth rest energy density $\rho$, pressure $p$ and unit four-velocity $u$ on a smooth spacetime with metric $g$ of signature $(-,+,+,+)$. Use $c=1$ and the Levi-Civita derivative $\nabla$. Suppose the fluid itself satisfies local conservation, $\nabla^a T_{ab}=0$, using $g^{ab}$ to raise indices.

Projection along $u$ gives the energy equation

$$
u^a\nabla_a\rho+(\rho+p)\nabla_a u^a=0.
$$

Projection into the rest space gives the Euler equation

$$
(\rho+p)u^a\nabla_a u^b=-(g^{ba}+u^b u^a)\nabla_a p.
$$

Neither projection requires division by $\rho+p$. For a gravitational origin of the conservation hypothesis when $T$ represents all matter, see [local stress-energy conservation from the Einstein equation](local-conservation-of-stress-energy.md).

## Depends on

- [Perfect-fluid stress tensor](perfect-fluid-stress-energy.md)
- [Spacetime and its metric-compatible connection](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)

## Proof depends on

None.

## Sources

- C. G. Tsagas, A. Challinor and R. Maartens, [*Relativistic cosmology and large-scale structure*](https://arxiv.org/pdf/0705.4397v3#page=16), Physics Reports 465 (2008), 61–147, authors' in-press manuscript [arXiv:0705.4397v3](https://arxiv.org/abs/0705.4397v3) (3 July 2008), §1.2.2, p. 11, (1.2.5) and the conservation comment; §1.3.3, p. 16, (1.3.17)–(1.3.19) and the discussion of zero inertial mass. The projected derivative, expansion and acceleration are written out using §1.2.1, p. 10, (1.2.2), and §1.3.1, p. 13, (1.3.1); the free momentum index is raised.
- D. Tong, [*General Relativity*](https://davidtong.org/pdfs/teaching/general-relativity/gr.pdf#page=194), Cambridge, Michaelmas 2019, PDF dated 24 November 2026, §4.5.4, p. 187, (4.53)–(4.55), with $p$ for $P$.
