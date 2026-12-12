# Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges

A $\gamma$-LQG quantum surface is an equivalence class of domain–field pairs modulo the Liouville coordinate change $\tilde{h} = h \circ \psi + Q\log|\psi'|$, and $\alpha$-quantum cones and wedges are the canonical infinite-volume surfaces parameterized on the infinite cylinder or strip.

Fix $\gamma \in (0, 2)$ and set the Liouville background charge $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$.

1. **Quantum surface:** A **$\gamma$-LQG quantum surface** (with $k \ge 0$ marked points) is an equivalence class of tuples $(D, h, z_1, \dots, z_k)$, where $D \subseteq \mathbb{C}$ is a planar domain, $h$ is a generalized function on $D$ locally absolutely continuous with respect to a planar GFF, and $z_1, \dots, z_k \in \overline{D}$, under $(D, h, z_1, \dots, z_k) \sim (\tilde{D}, \tilde{h}, \tilde{z}_1, \dots, \tilde{z}_k)$ whenever there exists a conformal bijection $\psi : \tilde{D} \to D$ with $\psi(\tilde{z}_j) = z_j$ ($1 \le j \le k$) and

$$
\tilde{h} = h \circ \psi + Q \log|\psi'|.
$$

2. **$\alpha$-quantum cone (cylinder coordinates):** Parameterize $\mathbb{C} \setminus \{0\}$ by the infinite cylinder $\mathcal{C} := \mathbb{R} \times [0, 2\pi)$ via $\psi(t + i\theta) = e^{-t - i\theta}$, where $t \to +\infty$ maps to $0$ (finite-mass end) and $t \to -\infty$ maps to $\infty$ (infinite-mass end). For $\alpha < Q$, an **$\alpha$-quantum cone** is the doubly-marked quantum surface $(\mathcal{C}, \tilde{h}, +\infty, -\infty)$ whose field $\tilde{h}$ in the **circle-average canonical embedding** (uniquely fixed by $\inf\{t \in \mathbb{R} : \tilde{h}_t = 0\} = 0$, where $\tilde{h}_t$ is the average of $\tilde{h}$ on $\{t\} \times [0, 2\pi)$) is the independent sum of its lateral (zero-circle-average) projection, having the same law as the lateral part of a whole-plane GFF on $\mathcal{C}$, and the radial average process $(\tilde{h}_t)_{t \in \mathbb{R}}$ defined by:
   - for $t \ge 0$ (approaching $0$), $\tilde{h}_t = B_t - (Q - \alpha) t$ where $(B_t)_{t \ge 0}$ is a standard real Brownian motion with $B_0 = 0$;
   - for $t < 0$ (approaching $\infty$, writing $s = -t > 0$), $\tilde{h}_{-s} = \widehat{B}_s + (Q - \alpha) s$ where $(\widehat{B}_s)_{s \ge 0}$ is an independent standard Brownian motion conditioned so that $\widehat{B}_s + (Q - \alpha) s > 0$ for all $s > 0$.
   The **$\gamma$-quantum cone** is the special case $\alpha = \gamma$ (with cone weight $W = 2\gamma(Q - \gamma) = 4 - \gamma^2$).

3. **$\alpha$-quantum wedge (strip coordinates):** Parameterize $\mathbb{H}$ by the infinite strip $\mathcal{S} := \mathbb{R} \times (0, \pi)$ via $\psi(t + i\theta) = e^{-t + i\theta}$ ($t \to +\infty$ maps to $0$ and $t \to -\infty$ maps to $\infty$). For $\alpha < Q$ (corresponding to **weight** $W := \gamma(Q + \frac{\gamma}{2} - \alpha) > \frac{\gamma^2}{2}$), a **thick $\alpha$-quantum wedge** is the doubly-marked quantum surface $(\mathcal{S}, \tilde{h}, +\infty, -\infty)$ whose field in the canonical embedding $\inf\{t \in \mathbb{R} : \tilde{h}_t = 0\} = 0$ (where $\tilde{h}_t$ is the average of $\tilde{h}$ on $\{t\} \times (0, \pi)$) is the independent sum of the lateral projection of a free-boundary GFF on $\mathcal{S}$ and the radial process $(\tilde{h}_t)_{t \in \mathbb{R}}$ with $\tilde{h}_t = B_{2t} - (Q - \alpha) t$ for $t \ge 0$ and $\tilde{h}_{-s} = \widehat{B}_{2s} + (Q - \alpha) s$ conditioned to stay strictly positive for all $s = -t > 0$. For $W \in (0, \frac{\gamma^2}{2})$, a **thin quantum wedge** of weight $W$ is the Poissonian bead chain of finite-volume quantum disks defined in Duplantier–Miller–Sheffield (Definition 4.15).

## Depends on

- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)

## Proof depends on

- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)

## Sources

- S. Sheffield, *Conformal weldings of random surfaces: SLE and the quantum gravity zipper*, Ann. Probab. 44 (2016), 3474–3545, [Project Euclid](https://doi.org/10.1214/15-AOP1055), Section 1.6.
- B. Duplantier, J. Miller, and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [SMF](https://doi.org/10.24033/ast.1149), Chapter 4 (Definitions 4.5, 4.10, and 4.15).
