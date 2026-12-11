# Semiclassical equations of motion and effective-mass tensor of a Bloch electron

In the semiclassical model of an isolated smooth Bloch band $E_n(\mathbf{k})$, a wave packet's mean position moves at the band group velocity and its crystal momentum responds to the external Lorentz force, with inverse effective-mass tensor $\hbar^{-2}\nabla_{\mathbf{k}}^2 E_n(\mathbf{k})$.

Let $d \in \{1, 2, 3\}$, $\hbar > 0$, carrier charge $q \in \mathbb{R} \setminus \{0\}$, and let $E_n \in C^2(\mathbb{R}^d;\mathbb{R})$ be an isolated energy band periodic under the reciprocal lattice $\Lambda^*$ of a Bravais lattice $\Lambda \subset \mathbb{R}^d$. For externally applied electric and magnetic fields $\mathbf{E}(\mathbf{r}, t)$ and $\mathbf{B}(\mathbf{r}, t)$ (with $\mathbf{B} = 0$ if $d < 3$) that vary slowly on the lattice scale and are too weak to induce interband Zener tunneling, the **semiclassical Bloch equations of motion** (without anomalous Berry-curvature velocity) for the wave-packet trajectory $(\mathbf{r}(t), \mathbf{k}(t))$ are

$$
\dot{\mathbf{r}}(t) = \mathbf{v}_n(\mathbf{k}(t)) := \frac{1}{\hbar}\nabla_{\mathbf{k}} E_n(\mathbf{k}(t)),
$$

$$
\hbar\dot{\mathbf{k}}(t) = \mathbf{F}_{\mathrm{ext}}(t) := q\big(\mathbf{E}(\mathbf{r}(t), t) + \dot{\mathbf{r}}(t) \times \mathbf{B}(\mathbf{r}(t), t)\big).
$$

The symmetric **inverse effective-mass tensor** of band $n$ at wavevector $\mathbf{k}$ is

$$
\big(M_n^{-1}(\mathbf{k})\big)_{ij} = \frac{1}{\hbar^2}\frac{\partial^2 E_n}{\partial k_i\,\partial k_j}(\mathbf{k}), \qquad 1 \le i, j \le d.
$$

By the chain rule, the wave-packet acceleration satisfies $\ddot{\mathbf{r}} = M_n^{-1}(\mathbf{k})\,\mathbf{F}_{\mathrm{ext}}$.

## Context

Semiclassical model of electron transport in solids. When a band carries nonzero Berry curvature $\mathbf{\Omega}_n(\mathbf{k})$, an additional anomalous velocity $-\dot{\mathbf{k}}\times\mathbf{\Omega}_n(\mathbf{k})$ enters $\dot{\mathbf{r}}$; here that term is excluded.

## Depends on

- [Reciprocal lattice](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/reciprocal.md)
- [Group velocity of a narrow-band wave packet](../../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

None.

## Expansion

Differentiating $\dot r_i(t) = \hbar^{-1}\partial_{k_i} E_n(\mathbf{k}(t))$ with respect to $t$ yields

$$
\ddot r_i = \frac{1}{\hbar}\sum_{j=1}^d \frac{\partial^2 E_n}{\partial k_i\,\partial k_j}\dot k_j = \sum_{j=1}^d \big(M_n^{-1}(\mathbf{k})\big)_{ij} F_{\mathrm{ext},j}.
$$

## Sources

- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 12, Eqs. (12.6)–(12.30), pp. 218–229.
- D. Xiao, M.-C. Chang and Q. Niu, "Berry phase effects on electronic properties", *Reviews of Modern Physics* 82, 1959–2007 (2010), Section II, [doi.org](https://doi.org/10.1103/RevModPhys.82.1959).
