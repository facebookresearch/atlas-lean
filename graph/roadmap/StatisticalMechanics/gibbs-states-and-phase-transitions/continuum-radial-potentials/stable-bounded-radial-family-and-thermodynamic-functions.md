# Stable bounded radial potential family and thermodynamic functions

A bounded microscopic core with a narrow zero-energy shell generates a uniformly stable family after adding any finite or countable collection of nonnegative radial attractions with bounded total mass. Every potential in the family has canonical and grand-canonical thermodynamic limits related by convex duality.

Let $M_L$ be the largest number of mutually unit-separated points in $[0,L]^3$. Then

$$
p:=\lim_{L\to\infty}\frac{M_L}{L^3}
$$

exists and belongs to $(0,\infty)$. Set $A:=3/(2p)$ and $\Delta:=10^{-3}$. For a sufficiently large parameter $t>1$, put $\ell_t=e^{-t}$ and $I_t=[\ell_t,(1+\Delta)\ell_t]$. Define a continuous nonnegative core $\psi_t$ that equals $t^2$ on $[0,\ell_t]\cup[(1+\Delta)\ell_t,1]$, vanishes on $[(1+\Delta/3)\ell_t,(1+2\Delta/3)\ell_t]\cup[1+1/t,\infty)$, and is affine on the intervening intervals.

Fix a nonnegative radial $C^1$ function $w$ on $\mathbb{R}^3$, supported in the unit ball and normalized by $\int_{\mathbb{R}^3}w=1$, and write $w_R(x)=R^{-3}w(x/R)$. The admissible family consists of

$$
\phi(x)=\psi_t(|x|)-t\sum_j\alpha_jw_{R_j}(x),
\qquad
R_j\geq1,
\quad
\alpha_j\geq0,
\quad
\sum_j\alpha_j\leq A+1.
$$

The index set may be empty, finite, or countable. Every such $\phi$ is bounded, continuous, and radial. For $t$ sufficiently large, every finite configuration satisfies the common stability estimate

$$
U^\phi(x_1,\ldots,x_N)\geq-\frac{t^2}{2}N.
$$

For a cube $\Lambda_L=[0,L]^3$, define

$$
H_\phi(\beta,d)
:=-\lim_{\substack{L\to\infty\\ n/L^3\to d}}
\frac{1}{tL^3}\log Z^\phi_{L,n}(\beta),
\qquad
Q_\phi(\beta,h)
:=\lim_{L\to\infty}\frac{1}{tL^3}\log\sum_{n\geq0}e^{thn}Z^\phi_{L,n}(\beta).
$$

These limits exist and are finite for every $\beta>0$ and $d\geq0$ or $h\in\mathbb{R}$. The function $H_\phi(\beta,\cdot)$ is convex and continuous, $H_\phi(\cdot,d)$ is concave, and $Q_\phi$ is jointly convex. They satisfy

$$
Q_\phi(\beta,h)=\sup_{d\geq0}\{hd-H_\phi(\beta,d)\},
\qquad
H_\phi(\beta,d)=\sup_{h\in\mathbb{R}}\{hd-Q_\phi(\beta,h)\}
\quad(d>0).
$$

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Sources

- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 2, Lemma 2.1 and Propositions 2.3 and 2.6, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
