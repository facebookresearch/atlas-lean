# Variational characterization of the scattering length

For a nonnegative radial potential of finite range, the zero-energy scattering solution is the unique minimizer of the two-body energy on a ball with boundary value $1$, and the minimum energy determines the scattering length.

Work in units with $\hbar^2/(2m) = 1$. Let $v : [0, \infty) \to [0, \infty)$ be a measurable function of finite range $R_0 > 0$, that is, $v(r) = 0$ for $r > R_0$, and write $v$ also for the radial function $x \mapsto v(|x|)$ on $\mathbb{R}^3$. For $R > R_0$ let $B_R = \{x \in \mathbb{R}^3 : 0 < |x| < R\}$, and for $\varphi$ in the Sobolev space $H^1(B_R)$ put

$$
\mathcal{E}_R[\varphi] = \int_{B_R} \Big( |\nabla \varphi(x)|^2 + \tfrac{1}{2}\, v(x)\, |\varphi(x)|^2 \Big)\, dx .
$$

**Theorem (Lieb–Yngvason, 2001).** Let $R > R_0$.

1. Among the functions $\varphi \in H^1(B_R)$ with $\varphi = 1$ on the sphere $|x| = R$, there is a unique minimizer $\varphi_0$ of $\mathcal{E}_R$. It is nonnegative and radial, $\varphi_0(x) = f_0(|x|)$ for a nonnegative function $f_0$ on $(0, R]$, and it satisfies $-\Delta \varphi_0 + \tfrac{1}{2} v \varphi_0 = 0$ in the sense of distributions on $B_R$, with $f_0(R) = 1$.
2. There is a number $a$, the scattering length of $v$, such that

    $$
    f_0(r) = f_0^{\mathrm{asymp}}(r) := \frac{1 - a/r}{1 - a/R} \qquad\text{for } R_0 < r < R,
    $$

    and the minimum value of $\mathcal{E}_R$ is $4\pi a / (1 - a/R)$.
3. For all $0 < r \le R$, $f_0(r) \ge f_0^{\mathrm{asymp}}(r)$, and $f_0$ is nondecreasing on $(0, R]$.

The source states parts 1 and 2 in dimension $n \ge 1$ for potentials whose negative part satisfies an integrability condition and has no negative-energy bound states, which holds when $v \ge 0$. With $\mu = \hbar^2/(2m)$ it writes the energy with $\mu |\nabla \varphi|^2$, the equation as $-\mu \Delta \varphi_0 + \tfrac{1}{2} v \varphi_0 = 0$, and the minimum in dimension $3$ as $4\pi\mu a/(1 - a/R)$. The number $a$ does not depend on $R$: by the source's Remark 1 after Theorem C.1, there is one function $F_0$ on $(0, \infty)$ with $f_0(r) = F_0(r)/F_0(R)$ for every $R > R_0$. Part 3 is its Lemma C.2 (A) and (B), stated for nonnegative $v$. In these units the scattering equation is the one that defines the [scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) on the Fournais–Solovej page.

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): the scattering length $a$ of $v$

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Appendix C, Theorem C.1 and Lemma C.2 (numbering as in arXiv:cond-mat/0610117v1; the book takes this appendix from E. H. Lieb and J. Yngvason, "The ground state energy of a dilute two-dimensional Bose gas", *Journal of Statistical Physics* 103 (2001), 509), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
