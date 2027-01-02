# Good unknown for a difference of water-wave solutions

Let $d\ge 1$ be an integer, $s>2+d/2$, $T>0$ and $g>0$. In the same fixed container, take two real solutions $(\eta_j,\psi_j)$ of the water-wave system with gravity $g$ and surface-tension coefficient one. For $j=1,2$ assume continuity on $[0,T]$ with values in $H^{s+1/2}(\mathbb R^d)\times H^s(\mathbb R^d)$ and strip separation at every time. Here $\eta_j$ is the elevation and $\psi_j$ is the trace of the velocity potential.

At each time put $\delta\eta=\eta_1-\eta_2$ and $\delta\psi=\psi_1-\psi_2$. With $G$ the Dirichlet–Neumann operator and $\nabla$ the horizontal gradient, define the good unknown for this ordered difference by

$$
\delta U=\delta\psi-T_{B_1}\delta\eta,\qquad
B_1=\frac{\nabla\eta_1\cdot\nabla\psi_1+G(\eta_1)\psi_1}{1+|\nabla\eta_1|^2}.
$$

The paraproduct $T_{B_1}$ uses the coefficient of the first solution. Use the cutoffs of (3.2): the smooth high-frequency cutoff vanishes for $|\xi|\le 1$ and equals one for $|\xi|\ge 2$. For small fixed $0<\varepsilon_1<\varepsilon_2$, the smooth homogeneous degree-zero cutoff on coefficient and input frequencies $(\theta,\xi)$ equals one for $|\theta|\le\varepsilon_1|\xi|$ and vanishes for $|\theta|\ge\varepsilon_2|\xi|$, with $\xi\ne0$.

## Depends on

- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md), for the solution variables.
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md), for the domain hypothesis.
- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), for the regularity of the two solutions.
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md), for $G(\eta_1)\psi_1$.
- [Bony paradifferential calculus and Alinhac's good unknown](bony-paradifferential-calculus-and-good-unknown.md), for the operator $T_a$ with the cutoffs fixed above.

## Proof depends on

This defines the comparison variable.

## Sources

- T. Alazard, N. Burq and C. Zuily, [*On the Water Waves Equations with Surface Tension*](https://arxiv.org/pdf/0906.4406v1#page=45), [arXiv:0906.4406v1](https://arxiv.org/abs/0906.4406v1), §6.2, (6.4) and Lemma 6.5 on p. 44 and the definition of $\delta U$ on p. 45; §3, (3.2), p. 12, for the paraproduct; §1, pp. 2–3, for the system and domain.
- Journal edition: T. Alazard, N. Burq and C. Zuily, *On the water-wave equations with surface tension*, *Duke Mathematical Journal* 158 (2011), no. 3, 413–499 (not read; unverified).
