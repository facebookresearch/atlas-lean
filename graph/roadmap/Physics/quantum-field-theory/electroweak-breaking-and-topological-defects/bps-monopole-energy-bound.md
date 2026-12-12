# Bogomolny–Prasad–Sommerfield energy bound for monopoles

The energy of a finite-energy static $\mathrm{SU}(2)$ Yang–Mills–Higgs field on $\mathbb{R}^3$ with $|\Phi| \to v > 0$ and potential $V \ge 0$ is at least $4\pi v |k| / e$, where $k \in \mathbb{Z} \cong \pi_2(S^2)$ is the winding number of the Higgs field at infinity. Equality holds exactly when $V(\Phi) \equiv 0$ and the Bogomolny equation $B_i = \pm D_i \Phi$ holds.

**Setting.** Let $e > 0$ and $v > 0$. Identify $\mathfrak{su}(2)$ with $\mathbb{R}^3$ via the basis $t_a = -\tfrac{i}{2} \sigma_a$, which satisfies $[t_a, t_b] = \sum_c \varepsilon_{abc} t_c$, and use the invariant inner product $\langle X, Y \rangle = -2 \operatorname{tr}(XY)$, for which $(t_a)$ is orthonormal. A static configuration is a pair of smooth maps $A_i : \mathbb{R}^3 \to \mathfrak{su}(2)$ ($i = 1, 2, 3$) and $\Phi : \mathbb{R}^3 \to \mathfrak{su}(2)$, with

$$
D_i \Phi = \partial_i \Phi + e [A_i, \Phi], \qquad F_{ij} = \partial_i A_j - \partial_j A_i + e [A_i, A_j], \qquad B_i = \tfrac12 \sum_{j,k} \varepsilon_{ijk} F_{jk},
$$

and energy, for a continuous potential $V : \mathfrak{su}(2) \to [0, \infty)$,

$$
E[A, \Phi] = \int_{\mathbb{R}^3} \left( \tfrac12 \sum_i |B_i|^2 + \tfrac12 \sum_i |D_i \Phi|^2 + V(\Phi) \right) d^3x .
$$

Assume $E < \infty$, $|\Phi(x)| \to v$ uniformly as $|x| \to \infty$, and $|x|^2 \left( |B(x)| + |D\Phi(x)| \right)$ bounded on $\mathbb{R}^3$. For $R$ large, $\Phi / |\Phi|$ restricts to a map from the sphere $\{|x| = R\}$ to the unit sphere $S^2 \subset \mathfrak{su}(2)$; its degree $k \in \mathbb{Z} \cong \pi_2(S^2)$ does not depend on $R$ and is the **magnetic winding number**, the monopole sector of [the homotopy classification of defects](homotopy-classification-of-topological-defects.md) for $\mathrm{SU}(2) \to \mathrm{U}(1)$.

**Theorem (Bogomolny 1976; Prasad–Sommerfield 1975).** Under these assumptions:

1. **Magnetic charge:** the limit $g_m = \lim_{R \to \infty} \oint_{|x| = R} \sum_i \langle B_i, \Phi/|\Phi| \rangle\, n_i\, dS$ exists, where $n$ is the outward unit normal, and $|g_m| = 4\pi |k| / e$.
2. **Energy bound:** $E[A, \Phi] \ge v\, |g_m| = \dfrac{4\pi v}{e} |k|$.
3. **Equality:** let $\epsilon = +1$ if $g_m \ge 0$ and $\epsilon = -1$ if $g_m < 0$. Then $E[A, \Phi] = 4\pi v |k| / e$ if and only if $V(\Phi(x)) = 0$ for all $x$ and the **Bogomolny equation** $B_i = \epsilon\, D_i \Phi$ holds on $\mathbb{R}^3$ for $i = 1, 2, 3$ (when $k = 0$, equality means $B = D\Phi = 0$).

The proof is the Bogomolny completion of squares, $E \ge \tfrac12 \int |B - \epsilon D\Phi|^2 + \epsilon \int \sum_i \langle B_i, D_i \Phi \rangle$, together with $\sum_i \partial_i \langle B_i, \Phi \rangle = \sum_i \langle B_i, D_i \Phi \rangle$, which follows from the Bianchi identity $\sum_i D_i B_i = 0$. The Bogomolny equation is the reduction to static fields on $\mathbb{R}^3$ of the self-duality equation of [the instanton bound](../../relativity-and-mathematical-physics/principal-bundles-and-yang-mills/self-dual-yang-mills-and-bogomolny-bound.md), with $\Phi$ as the fourth component of the gauge field.

## Depends on

- [Vacuum manifold and the homotopy classification of topological defects](homotopy-classification-of-topological-defects.md)

## Proof depends on

- [Vacuum manifold and the homotopy classification of topological defects](homotopy-classification-of-topological-defects.md)
- [Second Bianchi identity for principal connections](../../relativity-and-mathematical-physics/principal-bundles-and-yang-mills/second-bianchi-identity-for-principal-connections.md)

## Sources

- E. B. Bogomolny, "The stability of classical solutions", *Soviet Journal of Nuclear Physics* 24 (1976), 449–454.
- M. K. Prasad and C. M. Sommerfield, "Exact classical solution for the 't Hooft monopole and the Julia–Zee dyon", *Physical Review Letters* 35 (1975), 760–762. https://doi.org/10.1103/PhysRevLett.35.760
- A. Jaffe and C. Taubes, *Vortices and Monopoles: Structure of Static Gauge Theories*, Progress in Physics 2, Birkhäuser, 1980 (the Bogomolny bound, monopole number and asymptotic decay of finite-energy monopoles).
- N. Manton and P. Sutcliffe, *Topological Solitons*, Cambridge University Press, 2004. https://doi.org/10.1017/CBO9780511617034, chapter "Monopoles" (energy bound, magnetic charge and the Bogomolny equation).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 28 (magnetic monopoles from symmetry breaking).
