# Surface gravity of a Killing horizon and the zeroth law

**Theorem.** The surface gravity $\kappa$ of a Killing horizon ($\chi^b\nabla_b\chi^a = \kappa\chi^a$) is constant along each null generator and, under Einstein's equation with the dominant energy condition, on every connected Killing horizon (Wald, *Living Rev. Relativ.*, §2); Wald (*General Relativity*, §12.5 (not read; unverified)) also states constancy on bifurcate Killing horizons.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ and signature $(-, +, \dots, +)$ with Levi-Civita connection $\nabla$, and $\chi$ is a Killing vector field. A **Killing horizon** of $\chi$ is a smooth embedded null hypersurface $N \subset M$ such that $\chi$ vanishes nowhere on $N$ and is normal to $N$ at every point of $N$; then $\chi$ is null and tangent to $N$, and its integral curves on $N$ are reparametrized null generators of $N$. Since $\chi^b\chi_b = 0$ on $N$, the gradient $\nabla_a(\chi^b\chi_b)$ is normal to $N$, so there is a unique function $\kappa : N \to \mathbb{R}$, the **surface gravity**, with

$$
\nabla_a(\chi^b \chi_b) = -2\kappa\, \chi_a, \qquad \text{equivalently} \qquad \chi^b \nabla_b \chi^a = \kappa\, \chi^a \quad \text{on } N .
$$

Rescaling $\chi$ by a constant $c \neq 0$ multiplies $\kappa$ by $c$.

1. (Along generators.) $\chi^a \nabla_a \kappa = 0$ on $N$ (Wald, *Living Rev. Relativ.*, §2); Wald (*General Relativity*, §12.5 (not read; unverified)) also states $\kappa^2 = -\tfrac12 (\nabla_a\chi_b)(\nabla^a\chi^b)$ on $N$.
2. (Bifurcate horizons; Wald, *General Relativity*, §12.5 (not read; unverified).) Let $N_1, N_2$ be null hypersurfaces meeting transversally in a smooth spacelike surface $S$ of codimension two, with $\chi = 0$ on $S$, such that $N_i \setminus S$ is a Killing horizon of $\chi$ for $i = 1, 2$. Then $\kappa$ is constant on each connected component of $N_1 \setminus S$ and of $N_2 \setminus S$. No field equation is used.
3. (Zeroth law.) Let $n = 4$ and suppose $g$ satisfies Einstein's equation $G_{ab} = 8\pi T_{ab}$ (units $G = c = 1$) with a stress–energy tensor obeying the dominant energy condition: $-T^a{}_b u^b$ is future-directed causal or zero for every future-directed causal $u$. Then $\kappa$ is constant on every connected Killing horizon of $\chi$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)

## Proof sketch

For part 3. By part 1, $\kappa$ is constant along each null generator. The Killing equation and $\nabla_a\nabla_b\chi_c = R_{cba}{}^{d}\chi_d$ give, on $N$,

$$
\chi_{\lbrack a}\nabla_{b\rbrack}\kappa = -\chi_{\lbrack a}R_{b\rbrack c}\chi^c .
$$

The null generators of $N$ have vanishing expansion and shear, so the Raychaudhuri equation gives $R_{ab}\chi^a\chi^b=0$, hence $T_{ab}\chi^a\chi^b=0$ on $N$. By the dominant energy condition $-T^a{}_b\chi^b$ is causal or zero. It is orthogonal to the null vector $\chi$, so it is proportional to $\chi$, and by Einstein's equation $R_{ab}\chi^b$ is proportional to $\chi_a$ on $N$. The right-hand side of the identity therefore vanishes, and so do all derivatives of $\kappa$ tangent to $N$. Thus $\kappa$ is locally constant, hence constant on connected $N$.

## Sources

- R. M. Wald, "The thermodynamics of black holes", *Living Reviews in Relativity* 4 (2001), 6 ([arXiv:gr-qc/9912119v2](https://arxiv.org/abs/gr-qc/9912119v2)), §2, equations (3)–(4).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, §12.5 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §27.10 (not read; unverified).
