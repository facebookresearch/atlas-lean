# Green's reciprocity theorem for conductors

For two admissible potentials of one referenced conductor system in a linear dielectric with symmetric permittivity, each one's conductor potentials paired with the other's charges give the same number, the mutual field energy $\int\nabla\psi\cdot\epsilon\nabla\varphi$.

**Theorem (Green).** Let $\varphi$ and $\psi$ be admissible potentials of the same [referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md), with conductor potentials $V$ and $W$ and charges $Q$ and $P$. Then the integral below converges absolutely and

$$
\sum_{i=1}^nW_iQ_i=\int_\Omega\nabla\psi\cdot\epsilon\nabla\varphi\,dV=\sum_{i=1}^nV_iP_i .
$$

In particular, for $\psi=\varphi$,

$$
\sum_{i=1}^nV_iQ_i=2\,\mathcal E[\varphi]\ \ge0,
$$

with equality if and only if $\nabla\varphi$ vanishes identically. If moreover $\Omega$ is connected, equality forces $\varphi=0$ and $V=0$.

The first equality follows by integration by parts. Symmetry of $\epsilon$ identifies the two mutual-energy integrands and gives the second equality. Green's Article 6 formulates a related reciprocity for a closed conducting surface containing two points $p,p'$. A charge $Q$ at $p$ induces charge on the surface; the potential **from that surface charge alone** at $p'$ is unchanged when the source and observation points are interchanged. This is not a statement about the bare Coulomb potential in empty space.

## Depends on

- [Referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md)

## Proof depends on

- [Referenced conductor system in a linear dielectric](referenced-conductor-system-in-a-linear-dielectric.md)

## Expansion

Apply the divergence theorem to $\psi\,\epsilon\nabla\varphi$ on $\Omega_R=\Omega\cap B_R$ (for the enclosure, on $\Omega$ itself), using $\nabla\cdot(\psi\,\epsilon\nabla\varphi)=\nabla\psi\cdot\epsilon\nabla\varphi$. The outward normal of $\Omega_R$ on $\partial K_i$ is $-\nu$ and $\psi=W_i$ there, so that boundary contributes $W_iQ_i$. The sphere $|x|=R$ contributes $O(R^2\cdot R^{-1}\cdot R^{-2})=O(R^{-1})$, and the enclosure contributes nothing because $\psi=0$ on $\partial G$. Letting $R\to\infty$ gives the left equality, and exchanging the roles of $\varphi$ and $\psi$ together with $\epsilon^{\mathsf T}=\epsilon$ gives the right one. If $\mathcal E[\varphi]=0$ then $\nabla\varphi=0$ by uniform positivity of $\epsilon$, and conversely. If $\Omega$ is connected, $\varphi$ is then a constant that equals each $V_i$ and vanishes at infinity or on $\partial G$, so $\varphi=0$ and $V=0$.

## Sources

- G. Green, *An Essay on the Application of Mathematical Analysis to the Theories of Electricity and Magnetism*, Nottingham, 1828; reprinted in *Journal für die reine und angewandte Mathematik* in three parts; read in arXiv:0807.0088v1 ([arXiv](https://arxiv.org/abs/0807.0088v1)), Article 3 (the general theorem relating volume and surface integrals) and Article 6 (the reciprocal property of the potential induced on a conducting surface).
- J. C. Maxwell, *A Treatise on Electricity and Magnetism*, Volume 1, Clarendon Press, Oxford, 1873, Part I, Chapter III, Article 88, Theorem I, [Wikisource transcription](https://en.wikisource.org/wiki/A_Treatise_on_Electricity_and_Magnetism/Volume_1/Part_1/Chapter_3).
