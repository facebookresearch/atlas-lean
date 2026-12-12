# Finite-difference energies of a particle in a box

Replacing $-d^2/dx^2$ on $[0, L]$ with Dirichlet ends by the second difference on $N$ interior grid points gives $N$ energies $(\hbar^2/2m)(4/h^2)\sin^2(k\pi/(2(N+1)))$, each strictly below the exact box energy and converging to it with relative error at most $(k\pi)^2/(12(N+1)^2)$.

Let $m, L > 0$, $N \ge 1$, $h = L/(N + 1)$ and grid points $x_j = jh$. The discrete Hamiltonian acts on $u = (u_1, \dots, u_N)$, with $u_0 = u_{N+1} = 0$, as

$$
(H_N u)_j = \frac{\hbar^2}{2m}\cdot\frac{2u_j - u_{j-1} - u_{j+1}}{h^2}, \qquad 1 \le j \le N.
$$

Let $E_k = k^2\pi^2\hbar^2/(2mL^2)$ be the [particle-in-a-box energy levels](box-energy.md), written with $\hbar = h_{\mathrm P}/(2\pi)$.

**Theorem.** For $k = 1, \dots, N$:

1. $u^{(k)}_j = \sin(jk\pi/(N+1))$ is an eigenvector of $H_N$ with eigenvalue

    $$
    E^{(N)}_k = \frac{\hbar^2}{2m}\cdot\frac{4}{h^2}\sin^2\!\Big(\frac{k\pi}{2(N+1)}\Big),
    $$

    and these $N$ eigenvalues are distinct and are all the eigenvalues of $H_N$;

2. $0 < E^{(N)}_k < E_k$;
3. $1 - E^{(N)}_k/E_k \le \dfrac{(k\pi)^2}{12(N+1)^2}$, so for each fixed $k$, $E^{(N)}_k \to E_k$ as $N \to \infty$.

Part 1 is the specialization of the [Hückel path eigenvectors](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvector.md) and of the [distinctness of the Hückel path eigenvalues](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvalues-distinct.md) to $n = N$, $\alpha = \hbar^2/(mh^2)$ and $\beta = -\hbar^2/(2mh^2)\ne0$, since then $H_N$ is the Hückel matrix of the path and $\alpha+2\beta\cos(k\pi/(N+1)) = E^{(N)}_k$. The grid eigenvectors are the exact eigenfunctions $\sin(k\pi x/L)$ sampled at the grid points. Accuracy degrades with $k$: for the top level, $E^{(N)}_N/E_N \to 4/\pi^2$ as $N \to \infty$.

*Formalization note.* The Lean statement also assumes $\hbar > 0$ (its hypothesis hħ), which the statement above leaves implicit; the energies and their comparison with the continuum levels are stated under that hypothesis. It does not state the top-level limit $E^{(N)}_N/E_N \to 4/\pi^2$.

## Expansion

The identity $\sin((j - 1)\alpha) + \sin((j + 1)\alpha) = 2\cos\alpha\,\sin(j\alpha)$ with $\alpha = k\pi/(N+1)$ gives the eigen-equation, with $2 - 2\cos\alpha = 4\sin^2(\alpha/2)$; the boundary values vanish since $\sin 0 = \sin(k\pi) = 0$. The values $\sin^2(\alpha/2)$ are strictly increasing in $k \in \{1, \dots, N\}$, so the $N$ eigenvalues are distinct and exhaust the spectrum of the $N \times N$ symmetric matrix. With $x = k\pi/(2(N+1)) \in (0, \pi/2)$, $E^{(N)}_k/E_k = (\sin x/x)^2$; $\sin x < x$ gives part 2, and $\sin x \ge x - x^3/6$ gives $(\sin x/x)^2 \ge 1 - x^2/3$, which is part 3.

Statement prerequisites:

- [Particle-in-a-box energy levels](box-energy.md)

Proof prerequisites:

- [Particle-in-a-box energy levels](box-energy.md)
- [Hückel eigenvectors of a path graph](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvector.md)
- [Hückel path eigenvalues are distinct](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvalues-distinct.md)

## Sources

- MIT OpenCourseWare, 18.085 Computational Science and Engineering I, Fall 2008 (G. Strang), Lecture 26 transcript, [lecture notes](https://ocw.mit.edu/courses/18-085-computational-science-and-engineering-i-fall-2008/e477fbc2f9a22e26cf0672060560c124_a6sPpQXST5E.pdf): sine eigenvectors of the second-difference matrix and their eigenvalues $2 - 2\cos(k\pi h)$.
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): CO22, Schrödinger's equation (second-year computing practical).
