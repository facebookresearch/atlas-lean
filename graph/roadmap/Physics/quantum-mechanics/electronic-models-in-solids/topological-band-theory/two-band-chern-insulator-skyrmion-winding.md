# Berry curvature and skyrmion Chern number of a two-band insulator

For a gapped two-band Bloch Hamiltonian $h(\mathbf{k}) = d_0 I_2 + \mathbf{d}\cdot\boldsymbol{\sigma}$ on $\mathbb{T}^2$, the lower-band Berry curvature is half the pulled-back spherical area density of $\hat{\mathbf{d}} = \mathbf{d}/|\mathbf{d}|$, so its Chern number equals the mapping degree of $\hat{\mathbf{d}} : \mathbb{T}^2 \to S^2$.

**Theorem.** Let $d_0 \in C^\infty(\mathbb{T}^2;\mathbb{R})$ and $\mathbf{d} = (d_x, d_y, d_z) \in C^\infty(\mathbb{T}^2;\mathbb{R}^3)$ satisfy $|\mathbf{d}(\mathbf{k})| > 0$ for all $\mathbf{k} \in \mathbb{T}^2$, let $\hat{\mathbf{d}} = \mathbf{d}/|\mathbf{d}| : \mathbb{T}^2 \to S^2$, and consider the $2\times 2$ Hermitian Bloch Hamiltonian

$$
h(\mathbf{k}) = d_0(\mathbf{k})I_2 + \mathbf{d}(\mathbf{k})\cdot\boldsymbol{\sigma}.
$$

Its two eigenvalues $E_\pm(\mathbf{k}) = d_0(\mathbf{k}) \pm |\mathbf{d}(\mathbf{k})|$ are separated by a strictly positive gap $2\min_{\mathbb{T}^2}|\mathbf{d}| > 0$, with orthogonal eigenprojections

$$
P_\pm(\mathbf{k}) = \frac{1}{2}\big(I_2 \pm \hat{\mathbf{d}}(\mathbf{k})\cdot\boldsymbol{\sigma}\big).
$$

**1. Exact Berry curvature.** With the connection convention $\mathcal{A} = i\langle u|\nabla_{\mathbf{k}} u\rangle$, the Berry curvatures of the lower ($-$) and upper ($+$) bands are

$$
\Omega_\mp(\mathbf{k}) = \pm\frac{1}{2}\,\hat{\mathbf{d}}(\mathbf{k})\cdot\big(\partial_{k_x}\hat{\mathbf{d}}(\mathbf{k}) \times \partial_{k_y}\hat{\mathbf{d}}(\mathbf{k})\big).
$$

**2. Skyrmion degree formula.** The first Chern number of the lower band equals the Brouwer mapping degree (skyrmion winding number) of $\hat{\mathbf{d}} : \mathbb{T}^2 \to S^2$:

$$
C_- = \frac{1}{4\pi}\int_{\mathbb{T}^2} \hat{\mathbf{d}}\cdot(\partial_{k_x}\hat{\mathbf{d}} \times \partial_{k_y}\hat{\mathbf{d}})\,d^2 k = \deg(\hat{\mathbf{d}}) \in \mathbb{Z}, \qquad C_+ = -C_-.
$$

**3. Qi–Wu–Zhang lattice Chern insulator.** For the Qi–Wu–Zhang model on $[-\pi, \pi]^2$ with real mass parameter $m \notin \{-2, 0, 2\}$,

$$
\mathbf{d}(\mathbf{k}) = \big(\sin k_x,\ \sin k_y,\ m + \cos k_x + \cos k_y\big),
$$

the band gap is strictly positive and the lower-band Chern number evaluates to

$$
C_-(m) = \begin{cases} +1 & \text{if } -2 < m < 0, \\ -1 & \text{if } 0 < m < 2, \\ 0 & \text{if } |m| > 2. \end{cases}
$$

## Context

Concrete workhorse of two-dimensional Chern insulators: reduces band Chern numbers of arbitrary gapped two-band models (Qi–Wu–Zhang, Haldane honeycomb) to the spherical area covered by $\hat{\mathbf{d}}$.

## Depends on

- [Berry connection, Berry curvature and first Chern number of a two-dimensional Bloch band](berry-connection-curvature-and-band-chern-number.md)
- [The multiplier of the top-form integral](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/mapping-degree-by-integration/top-degree-pullback-and-integration.md)

## Proof depends on

- [Berry connection, Berry curvature and first Chern number of a two-dimensional Bloch band](berry-connection-curvature-and-band-chern-number.md)
- [Measuring degree on a regular fibre](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/mapping-degree-by-integration/signed-fibres-over-regular-values.md)

## Expansion

Substitute $P_- = \frac{1}{2}(I_2 - \hat{\mathbf{d}}\cdot\boldsymbol{\sigma})$ into the projector trace formula and apply $[\sigma_a, \sigma_b] = 2i\varepsilon_{abc}\sigma_c$ and $\operatorname{tr}(\sigma_c\sigma_d) = 2\delta_{cd}$ to obtain

$$
\Omega_-(\mathbf{k}) = i\operatorname{tr}\!\big(P_-[\partial_{k_x}P_-, \partial_{k_y}P_-]\big) = \frac{1}{2}\,\hat{\mathbf{d}}\cdot(\partial_{k_x}\hat{\mathbf{d}} \times \partial_{k_y}\hat{\mathbf{d}}),
$$

which is half the pullback of the standard area form on $S^2$. For the Qi–Wu–Zhang model, regular values at the north pole $(0,0,1)$ have preimages only at $(0,0), (\pi,0), (0,\pi), (\pi,\pi)$; summing signs of $\det D(d_x, d_y)$ over preimages of $(0,0,1)$ gives $+1$ for $-2 < m < 0$, $-1$ for $0 < m < 2$, and $0$ for $|m| > 2$.

## Sources

- X.-L. Qi, Y.-S. Wu and S.-C. Zhang, "Topological quantization of the spin Hall effect in two-dimensional paramagnetic semiconductors", *Physical Review B* 74, 085308 (2006), [doi.org](https://doi.org/10.1103/PhysRevB.74.085308).
- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Chapter 6, Sections 6.1–6.2, [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
- B. A. Bernevig and T. L. Hughes, *Topological Insulators and Topological Superconductors* (Princeton University Press, 2013), Chapter 8, [doi.org](https://doi.org/10.1515/9781400846733).
